/-
SPDX-License-Identifier: Apache-2.0
Constructive arithmetic adapted from Foundation-0/ground0, revision
24b81340554b4c2ab99bd8fd0125011df20e4425,
packages/omni-roller-operators-v1-lean/OmniRollerOperators.lean.
Only the arithmetic dependencies are retained. Names are local to the pass.
-/
namespace HoloEmit.E8

def D (p n : Nat) : Int := Int.subNatNat p n

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), nat_add_mid_swap k b l, ← Nat.add_assoc a b (k + l)]

theorem nat_zero_sub (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.pred ih

theorem nat_add_left_cancel {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem nat_le_of_add_le_add_left {k a b : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_add_both {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_lt_add_both {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have hs : (a + 1) + c ≤ b + c := Nat.add_le_add_right h1 c
  rw [Nat.add_assoc a 1 c, Nat.add_comm 1 c, ← Nat.add_assoc a c 1] at hs
  exact Nat.le_trans hs (Nat.add_le_add_left h2 b)

theorem nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_le_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  rw [Nat.add_comm (a - b) b]
  exact nat_add_sub_of_le h

theorem nat_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero =>
      rw [Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
  | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact nat_le_add_both ih h

theorem nat_mul_le_mul_right (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact nat_mul_le_mul_left k h

theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact nat_zero_sub b
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero => exact h
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero (a + 1) h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_succ_pred {a b : Nat} (h : a < b) : (b - a - 1) + 1 = b - a :=
  nat_sub_add_cancel (nat_sub_pos_of_lt h)

theorem subNatNat_of_le {p n : Nat} (h : n ≤ p) : Int.subNatNat p n = Int.ofNat (p - n) := by
  unfold Int.subNatNat
  have h0 : n - p = 0 := nat_sub_eq_zero_of_le h
  rw [h0]

theorem subNatNat_of_lt {p n : Nat} (h : p < n) :
    Int.subNatNat p n = Int.negSucc (n - p - 1) := by
  unfold Int.subNatNat
  have hp : 0 < n - p := nat_sub_pos_of_lt h
  cases hnp : n - p with
  | zero =>
      rw [hnp] at hp
      exact False.elim (Nat.lt_irrefl 0 hp)
  | succ k => rfl

theorem int_ofNat_eq_D (n : Nat) : Int.ofNat n = D n 0 :=
  (subNatNat_of_le (Nat.zero_le n)).symm

theorem int_negSucc_eq_D (k : Nat) : Int.negSucc k = D 0 (k + 1) := rfl

theorem int_negOfNat_eq_D (m : Nat) : Int.negOfNat m = D 0 m := by
  cases m with
  | zero => rfl
  | succ k => rfl

theorem int_exists_D (x : Int) : ∃ p n : Nat, x = D p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, int_ofNat_eq_D p⟩
  | negSucc k => exact ⟨0, k + 1, rfl⟩

theorem D_eq_of_cross (p1 n1 p2 n2 : Nat) (h : p1 + n2 = p2 + n1) : D p1 n1 = D p2 n2 := by
  unfold D
  cases nat_lt_or_ge p1 n1 with
  | inl h1 =>
      have h2 : p2 < n2 := by
        cases nat_lt_or_ge p2 n2 with
        | inl hh => exact hh
        | inr hh =>
            have t1 : p1 + n2 < n1 + n2 := nat_lt_add_both h1 (Nat.le_refl n2)
            have t2 : n2 + n1 ≤ p2 + n1 := Nat.add_le_add_right hh n1
            rw [Nat.add_comm n2 n1] at t2
            rw [h] at t1
            exact False.elim (Nat.not_le_of_gt t1 t2)
      rw [subNatNat_of_lt h1, subNatNat_of_lt h2]
      have hdiff : n1 - p1 = n2 - p2 := by
        have e1 : p1 + (n1 - p1) = n1 := nat_add_sub_of_le (Nat.le_of_lt h1)
        have e2 : p2 + (n2 - p2) = n2 := nat_add_sub_of_le (Nat.le_of_lt h2)
        have e3 : (p1 + p2) + (n1 - p1) = (p1 + p2) + (n2 - p2) := by
          calc (p1 + p2) + (n1 - p1)
              = p2 + (p1 + (n1 - p1)) := by rw [Nat.add_comm p1 p2, Nat.add_assoc p2 p1 (n1 - p1)]
            _ = p2 + n1 := by rw [e1]
            _ = p1 + n2 := h.symm
            _ = p1 + (p2 + (n2 - p2)) := by rw [e2]
            _ = (p1 + p2) + (n2 - p2) := by rw [← Nat.add_assoc p1 p2 (n2 - p2)]
        exact nat_add_left_cancel e3
      rw [hdiff]
  | inr h1 =>
      have h2 : n2 ≤ p2 := by
        cases nat_lt_or_ge p2 n2 with
        | inr hh => exact hh
        | inl hh =>
            have t1 : p2 + n1 < n2 + n1 := nat_lt_add_both hh (Nat.le_refl n1)
            have t2 : n1 + n2 ≤ p1 + n2 := Nat.add_le_add_right h1 n2
            rw [Nat.add_comm n1 n2] at t2
            rw [h] at t2
            exact False.elim (Nat.not_le_of_gt t1 t2)
      rw [subNatNat_of_le h1, subNatNat_of_le h2]
      have hdiff : p1 - n1 = p2 - n2 := by
        have e1 : n1 + (p1 - n1) = p1 := nat_add_sub_of_le h1
        have e2 : n2 + (p2 - n2) = p2 := nat_add_sub_of_le h2
        have e3 : (n1 + n2) + (p1 - n1) = (n1 + n2) + (p2 - n2) := by
          calc (n1 + n2) + (p1 - n1)
              = n2 + (n1 + (p1 - n1)) := by rw [Nat.add_comm n1 n2, Nat.add_assoc n2 n1 (p1 - n1)]
            _ = n2 + p1 := by rw [e1]
            _ = p1 + n2 := Nat.add_comm n2 p1
            _ = p2 + n1 := h
            _ = n1 + p2 := Nat.add_comm p2 n1
            _ = n1 + (n2 + (p2 - n2)) := by rw [e2]
            _ = (n1 + n2) + (p2 - n2) := by rw [← Nat.add_assoc n1 n2 (p2 - n2)]
        exact nat_add_left_cancel e3
      rw [hdiff]

theorem D_add (p1 n1 p2 n2 : Nat) : D p1 n1 + D p2 n2 = D (p1 + p2) (n1 + n2) := by
  cases nat_lt_or_ge p1 n1 with
  | inl lt1 =>
      have e1 : D p1 n1 = Int.negSucc (n1 - p1 - 1) := subNatNat_of_lt lt1
      have r1 : p1 + ((n1 - p1 - 1) + 1) = n1 := by
        rw [nat_sub_succ_pred lt1]; exact nat_add_sub_of_le (Nat.le_of_lt lt1)
      cases nat_lt_or_ge p2 n2 with
      | inl lt2 =>
          have e2 : D p2 n2 = Int.negSucc (n2 - p2 - 1) := subNatNat_of_lt lt2
          have r2 : p2 + ((n2 - p2 - 1) + 1) = n2 := by
            rw [nat_sub_succ_pred lt2]; exact nat_add_sub_of_le (Nat.le_of_lt lt2)
          rw [e1, e2]
          change Int.negSucc ((n1 - p1 - 1) + (n2 - p2 - 1) + 1) = D (p1 + p2) (n1 + n2)
          rw [int_negSucc_eq_D]
          apply D_eq_of_cross
          rw [Nat.zero_add]
          calc n1 + n2
              = (p1 + ((n1 - p1 - 1) + 1)) + (p2 + ((n2 - p2 - 1) + 1)) := by rw [r1, r2]
            _ = (p1 + p2) + (((n1 - p1 - 1) + 1) + ((n2 - p2 - 1) + 1)) := nat_add_four_swap _ _ _ _
            _ = (p1 + p2) + ((n1 - p1 - 1) + (n2 - p2 - 1) + 1 + 1) := by
                rw [Nat.add_assoc (n1 - p1 - 1) 1 ((n2 - p2 - 1) + 1),
                    nat_add_mid_swap 1 (n2 - p2 - 1) 1,
                    ← Nat.add_assoc (n1 - p1 - 1) (n2 - p2 - 1) (1 + 1),
                    ← Nat.add_assoc ((n1 - p1 - 1) + (n2 - p2 - 1)) 1 1]
      | inr ge2 =>
          have e2 : D p2 n2 = Int.ofNat (p2 - n2) := subNatNat_of_le ge2
          have r2 : n2 + (p2 - n2) = p2 := nat_add_sub_of_le ge2
          rw [e1, e2]
          change D (p2 - n2) ((n1 - p1 - 1) + 1) = D (p1 + p2) (n1 + n2)
          apply D_eq_of_cross
          calc (p2 - n2) + (n1 + n2)
              = n1 + (n2 + (p2 - n2)) := by
                  rw [Nat.add_comm (p2 - n2) (n1 + n2), Nat.add_assoc n1 n2 (p2 - n2)]
            _ = n1 + p2 := by rw [r2]
            _ = (p1 + ((n1 - p1 - 1) + 1)) + p2 := by rw [r1]
            _ = (p1 + p2) + ((n1 - p1 - 1) + 1) := by
                rw [Nat.add_assoc p1 ((n1 - p1 - 1) + 1) p2,
                    Nat.add_comm ((n1 - p1 - 1) + 1) p2,
                    ← Nat.add_assoc p1 p2 ((n1 - p1 - 1) + 1)]
  | inr ge1 =>
      have e1 : D p1 n1 = Int.ofNat (p1 - n1) := subNatNat_of_le ge1
      have r1 : n1 + (p1 - n1) = p1 := nat_add_sub_of_le ge1
      cases nat_lt_or_ge p2 n2 with
      | inl lt2 =>
          have e2 : D p2 n2 = Int.negSucc (n2 - p2 - 1) := subNatNat_of_lt lt2
          have r2 : p2 + ((n2 - p2 - 1) + 1) = n2 := by
            rw [nat_sub_succ_pred lt2]; exact nat_add_sub_of_le (Nat.le_of_lt lt2)
          rw [e1, e2]
          change D (p1 - n1) ((n2 - p2 - 1) + 1) = D (p1 + p2) (n1 + n2)
          apply D_eq_of_cross
          calc (p1 - n1) + (n1 + n2)
              = (n1 + (p1 - n1)) + n2 := by
                  rw [← Nat.add_assoc (p1 - n1) n1 n2, Nat.add_comm (p1 - n1) n1]
            _ = p1 + n2 := by rw [r1]
            _ = p1 + (p2 + ((n2 - p2 - 1) + 1)) := by rw [r2]
            _ = (p1 + p2) + ((n2 - p2 - 1) + 1) := (Nat.add_assoc p1 p2 _).symm
      | inr ge2 =>
          have e2 : D p2 n2 = Int.ofNat (p2 - n2) := subNatNat_of_le ge2
          have r2 : n2 + (p2 - n2) = p2 := nat_add_sub_of_le ge2
          rw [e1, e2]
          change Int.ofNat ((p1 - n1) + (p2 - n2)) = D (p1 + p2) (n1 + n2)
          rw [int_ofNat_eq_D]
          apply D_eq_of_cross
          rw [Nat.add_zero, Nat.add_comm ((p1 - n1) + (p2 - n2)) (n1 + n2),
              nat_add_four_swap n1 n2 (p1 - n1) (p2 - n2), r1, r2]

theorem D_neg (p n : Nat) : -(D p n) = D n p := by
  cases nat_lt_or_ge p n with
  | inl lt1 =>
      have e1 : D p n = Int.negSucc (n - p - 1) := subNatNat_of_lt lt1
      have r1 : p + ((n - p - 1) + 1) = n := by
        rw [nat_sub_succ_pred lt1]; exact nat_add_sub_of_le (Nat.le_of_lt lt1)
      rw [e1]
      change Int.ofNat ((n - p - 1) + 1) = D n p
      rw [int_ofNat_eq_D]
      apply D_eq_of_cross
      rw [Nat.add_zero, Nat.add_comm ((n - p - 1) + 1) p, r1, Nat.add_zero]
  | inr ge1 =>
      have e1 : D p n = Int.ofNat (p - n) := subNatNat_of_le ge1
      have r1 : n + (p - n) = p := nat_add_sub_of_le ge1
      rw [e1]
      cases hk : p - n with
      | zero =>
          change D 0 0 = D n p
          apply D_eq_of_cross
          rw [Nat.zero_add, Nat.add_zero]
          rw [hk, Nat.add_zero] at r1
          exact r1.symm
      | succ k =>
          change Int.negSucc k = D n p
          rw [int_negSucc_eq_D]
          apply D_eq_of_cross
          rw [Nat.zero_add]
          rw [hk] at r1
          exact r1.symm

theorem D_sub (p1 n1 p2 n2 : Nat) : D p1 n1 - D p2 n2 = D (p1 + n2) (n1 + p2) := by
  change D p1 n1 + -(D p2 n2) = D (p1 + n2) (n1 + p2)
  rw [D_neg, D_add]

theorem nat_mul_balance_pos_pos (p1 n1 p2 n2 d1 d2 : Nat)
    (h1 : p1 = n1 + d1) (h2 : p2 = n2 + d2) :
    d1 * d2 + (p1 * n2 + n1 * p2) = (p1 * p2 + n1 * n2) + 0 := by
  rw [Nat.add_zero, h1, h2]
  rw [nat_add_mul n1 d1 n2, Nat.mul_add n1 n2 d2,
      nat_add_mul n1 d1 (n2 + d2), Nat.mul_add n1 n2 d2, Nat.mul_add d1 n2 d2]
  -- LHS: d1*d2 + ((n1*n2 + d1*n2) + (n1*n2 + n1*d2))
  -- RHS: ((n1*n2 + n1*d2) + (d1*n2 + d1*d2)) + n1*n2
  calc d1 * d2 + ((n1 * n2 + d1 * n2) + (n1 * n2 + n1 * d2))
      = ((n1 * n2 + n1 * d2) + (n1 * n2 + d1 * n2)) + d1 * d2 := by
          rw [Nat.add_comm (d1 * d2) _, Nat.add_comm (n1 * n2 + d1 * n2) (n1 * n2 + n1 * d2)]
    _ = ((n1 * n2 + n1 * d2) + (d1 * n2 + d1 * d2)) + n1 * n2 := by
          rw [Nat.add_assoc (n1 * n2 + n1 * d2) (n1 * n2 + d1 * n2) (d1 * d2),
              Nat.add_assoc (n1 * n2) (d1 * n2) (d1 * d2),
              Nat.add_comm (n1 * n2) (d1 * n2 + d1 * d2),
              ← Nat.add_assoc (n1 * n2 + n1 * d2) (d1 * n2 + d1 * d2) (n1 * n2)]

theorem nat_mul_balance_pos_neg (p1 n1 p2 n2 d1 d2 : Nat)
    (h1 : p1 = n1 + d1) (h2 : n2 = p2 + d2) :
    0 + (p1 * n2 + n1 * p2) = (p1 * p2 + n1 * n2) + d1 * d2 := by
  rw [Nat.zero_add, h1, h2]
  rw [nat_add_mul n1 d1 (p2 + d2), Nat.mul_add n1 p2 d2, Nat.mul_add d1 p2 d2,
      nat_add_mul n1 d1 p2]
  -- LHS: ((n1*p2 + n1*d2) + (d1*p2 + d1*d2)) + n1*p2
  -- RHS: ((n1*p2 + d1*p2) + (n1*p2 + n1*d2)) + d1*d2
  calc ((n1 * p2 + n1 * d2) + (d1 * p2 + d1 * d2)) + n1 * p2
      = (n1 * p2 + n1 * d2) + ((n1 * p2 + d1 * p2) + d1 * d2) := by
          rw [Nat.add_assoc (n1 * p2 + n1 * d2) (d1 * p2 + d1 * d2) (n1 * p2),
              Nat.add_comm (d1 * p2 + d1 * d2) (n1 * p2),
              ← Nat.add_assoc (n1 * p2) (d1 * p2) (d1 * d2)]
    _ = ((n1 * p2 + d1 * p2) + (n1 * p2 + n1 * d2)) + d1 * d2 := by
          rw [← Nat.add_assoc (n1 * p2 + n1 * d2) (n1 * p2 + d1 * p2) (d1 * d2),
              Nat.add_comm (n1 * p2 + n1 * d2) (n1 * p2 + d1 * p2)]

theorem D_mul (p1 n1 p2 n2 : Nat) :
    D p1 n1 * D p2 n2 = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  cases nat_lt_or_ge p1 n1 with
  | inl lt1 =>
      have e1 : D p1 n1 = Int.negSucc (n1 - p1 - 1) := subNatNat_of_lt lt1
      have r1 : n1 = p1 + ((n1 - p1 - 1) + 1) := by
        rw [nat_sub_succ_pred lt1]; exact (nat_add_sub_of_le (Nat.le_of_lt lt1)).symm
      cases nat_lt_or_ge p2 n2 with
      | inl lt2 =>
          have e2 : D p2 n2 = Int.negSucc (n2 - p2 - 1) := subNatNat_of_lt lt2
          have r2 : n2 = p2 + ((n2 - p2 - 1) + 1) := by
            rw [nat_sub_succ_pred lt2]; exact (nat_add_sub_of_le (Nat.le_of_lt lt2)).symm
          rw [e1, e2]
          change Int.ofNat (((n1 - p1 - 1) + 1) * ((n2 - p2 - 1) + 1)) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [int_ofNat_eq_D]
          apply D_eq_of_cross
          have hb := nat_mul_balance_pos_pos n1 p1 n2 p2 _ _ r1 r2
          rw [Nat.add_comm (n1 * n2) (p1 * p2), Nat.add_comm (n1 * p2) (p1 * n2)] at hb
          exact hb
      | inr ge2 =>
          have e2 : D p2 n2 = Int.ofNat (p2 - n2) := subNatNat_of_le ge2
          have r2 : p2 = n2 + (p2 - n2) := (nat_add_sub_of_le ge2).symm
          rw [e1, e2]
          change Int.negOfNat (((n1 - p1 - 1) + 1) * (p2 - n2)) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [int_negOfNat_eq_D]
          apply D_eq_of_cross
          have hb := nat_mul_balance_pos_neg n1 p1 n2 p2 _ _ r1 r2
          rw [Nat.add_comm (n1 * n2) (p1 * p2), Nat.add_comm (n1 * p2) (p1 * n2)] at hb
          exact hb
  | inr ge1 =>
      have e1 : D p1 n1 = Int.ofNat (p1 - n1) := subNatNat_of_le ge1
      have r1 : p1 = n1 + (p1 - n1) := (nat_add_sub_of_le ge1).symm
      cases nat_lt_or_ge p2 n2 with
      | inl lt2 =>
          have e2 : D p2 n2 = Int.negSucc (n2 - p2 - 1) := subNatNat_of_lt lt2
          have r2 : n2 = p2 + ((n2 - p2 - 1) + 1) := by
            rw [nat_sub_succ_pred lt2]; exact (nat_add_sub_of_le (Nat.le_of_lt lt2)).symm
          rw [e1, e2]
          change Int.negOfNat ((p1 - n1) * ((n2 - p2 - 1) + 1)) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [int_negOfNat_eq_D]
          apply D_eq_of_cross
          exact nat_mul_balance_pos_neg p1 n1 p2 n2 _ _ r1 r2
      | inr ge2 =>
          have e2 : D p2 n2 = Int.ofNat (p2 - n2) := subNatNat_of_le ge2
          have r2 : p2 = n2 + (p2 - n2) := (nat_add_sub_of_le ge2).symm
          rw [e1, e2]
          change Int.ofNat ((p1 - n1) * (p2 - n2)) = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [int_ofNat_eq_D]
          apply D_eq_of_cross
          exact nat_mul_balance_pos_pos p1 n1 p2 n2 _ _ r1 r2

theorem D_le_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 ≤ p2 + n1) : D p1 n1 ≤ D p2 n2 := by
  change (D p2 n2 - D p1 n1).NonNeg
  rw [D_sub]
  have e : D (p2 + n1) (n2 + p1) = Int.ofNat ((p2 + n1) - (n2 + p1)) := by
    unfold D
    rw [Nat.add_comm n2 p1]
    exact subNatNat_of_le h
  rw [e]
  exact Int.NonNeg.mk ((p2 + n1) - (n2 + p1))

theorem D_cross_of_le {p1 n1 p2 n2 : Nat} (h : D p1 n1 ≤ D p2 n2) : p1 + n2 ≤ p2 + n1 := by
  change (D p2 n2 - D p1 n1).NonNeg at h
  rw [D_sub] at h
  cases nat_lt_or_ge (p2 + n1) (n2 + p1) with
  | inl hlt =>
      have e : D (p2 + n1) (n2 + p1) = Int.negSucc ((n2 + p1) - (p2 + n1) - 1) :=
        subNatNat_of_lt hlt
      rw [e] at h
      cases h
  | inr hge =>
      rw [Nat.add_comm n2 p1] at hge
      exact hge

theorem D_lt_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 < p2 + n1) : D p1 n1 < D p2 n2 := by
  change D p1 n1 + D 1 0 ≤ D p2 n2
  rw [D_add, Nat.add_zero]
  apply D_le_of_cross
  rw [Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1]
  exact h

theorem D_cross_of_lt {p1 n1 p2 n2 : Nat} (h : D p1 n1 < D p2 n2) : p1 + n2 < p2 + n1 := by
  change D p1 n1 + D 1 0 ≤ D p2 n2 at h
  rw [D_add, Nat.add_zero] at h
  have hc := D_cross_of_le h
  rw [Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1] at hc
  exact hc

/-! ### Axiom-Free `Int` Ring & Order Laws -/

theorem int_add_comm (a b : Int) : a + b = b + a := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rw [D_add, D_add, Nat.add_comm p1 p2, Nat.add_comm n1 n2]

theorem int_add_assoc (a b c : Int) : (a + b) + c = a + (b + c) := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_add, D_add, D_add, D_add, Nat.add_assoc p1 p2 p3, Nat.add_assoc n1 n2 n3]

theorem int_zero_add (a : Int) : (0 : Int) + a = a := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  change D 0 0 + D p n = D p n
  rw [D_add, Nat.zero_add, Nat.zero_add]

theorem int_add_zero (a : Int) : a + (0 : Int) = a := by
  rw [int_add_comm, int_zero_add]

theorem int_add_neg_self (a : Int) : a + (-a) = (0 : Int) := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  rw [D_neg, D_add]
  change D (p + n) (n + p) = D 0 0
  apply D_eq_of_cross
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm p n]

theorem int_neg_add_self (a : Int) : (-a) + a = (0 : Int) := by
  rw [int_add_comm, int_add_neg_self]

theorem int_sub_eq_add_neg (a b : Int) : a - b = a + (-b) := rfl

theorem int_neg_neg (a : Int) : -(-a) = a := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  rw [D_neg, D_neg]

theorem int_neg_add (a b : Int) : -(a + b) = (-a) + (-b) := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rw [D_add, D_neg, D_neg, D_neg, D_add]

theorem int_mul_comm (a b : Int) : a * b = b * a := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rw [D_mul, D_mul, Nat.mul_comm p1 p2, Nat.mul_comm n1 n2,
      Nat.mul_comm p1 n2, Nat.mul_comm n1 p2, Nat.add_comm (n2 * p1) (p2 * n1)]

theorem int_one_mul (a : Int) : (1 : Int) * a = a := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  change D 1 0 * D p n = D p n
  rw [D_mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]

theorem int_mul_one (a : Int) : a * (1 : Int) = a := by
  rw [int_mul_comm, int_one_mul]

theorem int_mul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_add, D_mul, D_mul, D_mul, D_add]
  rw [Nat.mul_add p1 p2 p3, Nat.mul_add n1 n2 n3, Nat.mul_add p1 n2 n3, Nat.mul_add n1 p2 p3]
  rw [nat_add_four_swap (p1 * p2) (p1 * p3) (n1 * n2) (n1 * n3)]
  rw [nat_add_four_swap (p1 * n2) (p1 * n3) (n1 * p2) (n1 * p3)]

theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [int_mul_comm (a + b) c, int_mul_add, int_mul_comm c a, int_mul_comm c b]

theorem int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rw [D_neg, D_mul, D_mul, D_neg, Nat.add_comm (n1 * p2) (p1 * n2), Nat.add_comm (n1 * n2) (p1 * p2)]

theorem int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rw [int_mul_comm a (-b), int_neg_mul, int_mul_comm b a]

theorem int_mul_assoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_mul, D_mul, D_mul, D_mul]
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  have h1 : (p1 * (p2 * p3) + n1 * (n2 * p3)) + (p1 * (n2 * n3) + n1 * (p2 * n3)) =
      (p1 * (p2 * p3) + p1 * (n2 * n3)) + (n1 * (p2 * n3) + n1 * (n2 * p3)) := by
    rw [nat_add_four_swap (p1 * (p2 * p3)) (n1 * (n2 * p3)) (p1 * (n2 * n3)) (n1 * (p2 * n3)),
        Nat.add_comm (n1 * (n2 * p3)) (n1 * (p2 * n3))]
  have h2 : (p1 * (p2 * n3) + n1 * (n2 * n3)) + (p1 * (n2 * p3) + n1 * (p2 * p3)) =
      (p1 * (p2 * n3) + p1 * (n2 * p3)) + (n1 * (p2 * p3) + n1 * (n2 * n3)) := by
    rw [nat_add_four_swap (p1 * (p2 * n3)) (n1 * (n2 * n3)) (p1 * (n2 * p3)) (n1 * (p2 * p3)),
        Nat.add_comm (n1 * (n2 * n3)) (n1 * (p2 * p3))]
  rw [h1, h2]

theorem int_le_refl (a : Int) : a ≤ a := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  exact D_le_of_cross (Nat.le_refl (p + n))

theorem int_le_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  have c1 := D_cross_of_le h1
  have c2 := D_cross_of_le h2
  have s2 : (p2 + n2) + (p1 + n3) ≤ (p2 + n2) + (p3 + n1) := by
    calc (p2 + n2) + (p1 + n3)
        = (p1 + n2) + (p2 + n3) := by
            rw [nat_add_four_swap p2 n2 p1 n3, Nat.add_comm p2 p1,
                ← nat_add_four_swap p1 n2 p2 n3]
      _ ≤ (p2 + n1) + (p3 + n2) := nat_le_add_both c1 c2
      _ = (p2 + n2) + (p3 + n1) := by
            rw [nat_add_four_swap p2 n1 p3 n2, Nat.add_comm n1 n2,
                ← nat_add_four_swap p2 n2 p3 n1]
  exact D_le_of_cross (nat_le_of_add_le_add_left s2)

theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  exact D_le_of_cross (Nat.le_of_lt (D_cross_of_lt h))

theorem int_lt_of_lt_of_le {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  have c1 := D_cross_of_lt h1
  have c2 := D_cross_of_le h2
  have t := nat_lt_add_both c1 c2
  have lhs : (p1 + n2) + (p2 + n3) = (p2 + n2) + (p1 + n3) := by
    rw [nat_add_four_swap p1 n2 p2 n3, Nat.add_comm p1 p2,
        ← nat_add_four_swap p2 n2 p1 n3]
  have rhs : (p2 + n1) + (p3 + n2) = (p2 + n2) + (p3 + n1) := by
    rw [nat_add_four_swap p2 n1 p3 n2, Nat.add_comm n1 n2,
        ← nat_add_four_swap p2 n2 p3 n1]
  rw [lhs, rhs] at t
  have hlt : (p2 + n2) + (p1 + n3 + 1) ≤ (p2 + n2) + (p3 + n1) := by
    rw [← Nat.add_assoc (p2 + n2) (p1 + n3) 1]
    exact t
  exact D_lt_of_cross (nat_le_of_add_le_add_left hlt)

theorem int_lt_irrefl (a : Int) (h : a < a) : False := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  exact Nat.lt_irrefl (p + n) (D_cross_of_lt h)

theorem int_le_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  exact D_eq_of_cross p1 n1 p2 n2 (Nat.le_antisymm (D_cross_of_le h1) (D_cross_of_le h2))

theorem int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  cases nat_lt_or_ge (p1 + n2) (p2 + n1) with
  | inl h => exact Or.inl (D_lt_of_cross h)
  | inr h => exact Or.inr (D_le_of_cross h)

theorem int_add_le_add_right {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_add, D_add]
  apply D_le_of_cross
  rw [nat_add_four_swap p1 p3 n2 n3, nat_add_four_swap p2 p3 n1 n3]
  exact Nat.add_le_add_right (D_cross_of_le h) (p3 + n3)

theorem int_add_le_add_left {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b := by
  rw [int_add_comm c a, int_add_comm c b]
  exact int_add_le_add_right h c

theorem int_add_lt_add_right {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_add, D_add]
  apply D_lt_of_cross
  rw [nat_add_four_swap p1 p3 n2 n3, nat_add_four_swap p2 p3 n1 n3]
  exact nat_lt_add_both (D_cross_of_lt h) (Nat.le_refl (p3 + n3))

theorem int_add_le_add_both {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  int_le_trans (int_add_le_add_right h1 c) (int_add_le_add_left h2 b)

theorem int_add_lt_add_of_lt_of_le {a b c d : Int} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  int_lt_of_lt_of_le (int_add_lt_add_right h1 c) (int_add_le_add_left h2 b)

theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  have h1 := int_add_le_add_right h (-a)
  rw [int_add_neg_self] at h1
  exact h1

theorem int_le_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  have h1 := int_add_le_add_right h a
  rw [int_zero_add, int_sub_eq_add_neg, int_add_assoc, int_neg_add_self, int_add_zero] at h1
  exact h1

theorem int_nonneg_exists_nat {a : Int} (h : (0 : Int) ≤ a) : ∃ k : Nat, a = Int.ofNat k := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  have hc : n ≤ p := by
    have h0 : D 0 0 ≤ D p n := h
    have c := D_cross_of_le h0
    rw [Nat.zero_add, Nat.add_zero] at c
    exact c
  exact ⟨p - n, subNatNat_of_le hc⟩

theorem int_ofNat_mul (a b : Nat) : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl

theorem int_ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : Int.ofNat a ≤ Int.ofNat b := by
  rw [int_ofNat_eq_D, int_ofNat_eq_D]
  apply D_le_of_cross
  rw [Nat.add_zero, Nat.add_zero]
  exact h

theorem int_mul_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) :
    (0 : Int) ≤ a * b := by
  rcases int_nonneg_exists_nat ha with ⟨ka, rfl⟩
  rcases int_nonneg_exists_nat hb with ⟨kb, rfl⟩
  rw [int_ofNat_mul]
  exact int_ofNat_le_ofNat (Nat.zero_le (ka * kb))

theorem int_mul_le_mul_of_nonneg_left {c a b : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  apply int_le_of_sub_nonneg
  have heq : c * b - c * a = c * (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_mul_add, int_mul_neg]
  rw [heq]
  exact int_mul_nonneg hc (int_sub_nonneg_of_le h)

theorem int_mul_le_mul_of_nonneg_right {c a b : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left hc h

end HoloEmit.E8
