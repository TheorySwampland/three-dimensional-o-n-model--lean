module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Step

/-! Multiplicative prices for a fixed finite set of marks. Only the
ordinary endpoint at large distance receives the far-field price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory Dipole Bridge.Arm
open Dipole.Label (doubles atSites)

structure Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Domain)
    (w : Site → ℝ) (r B : ℝ) (M : ℕ) : Prop where
  root : 0 < r
  charge : 0 ≤ B
  nonneg : ∀ x, 0 ≤ w x
  near : ∀ x ∈ D.centers, ∀ z, D.zone x z → w z = r
  pair : ∀ x ∈ D.sites, ∀ y ∈ D.sites, x ≠ y → twoPoint ν (x-y) ≤ w x * w y
  insert : ∀ x Y, (x::Y).Nodup → (∀ z ∈ x::Y, z ∈ D.centers) → Y.length+1 ≤ M →
    ∃ f : Site → Site, Choice D f ∧
      (r^2)^(Y.length+1) / 2 ≤ pad ν f x Y ∧
      (∀ z ∈ D.sites, z ≠ x → value ν [x] [] [] [z,f x] ≤ B * w z * r) ∧
      (∀ y, Y = [y] → value ν [x] [y] [f y] [f x] ≤ B^2 * r^2)

def cost (w : Site → ℝ) (B : ℝ) (X Y P N : List Site) :=
  B^(X.length + Y.length) * price w P * price w N

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (w : Site → ℝ) (B C : ℝ)
    (X Y P N : List Site) := value ν X Y P N ≤ C * cost w B X Y P N

def Level (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Domain)
    (w : Site → ℝ) (B : ℝ) (m n : ℕ) (C : ℝ) : Prop :=
  ∀ X Y P N : List Site, X.length + Y.length ≤ m → P.length + N.length ≤ n →
    Layout D X Y P N → 2*X.length + P.length = 2*Y.length + N.length → Bound ν w B C X Y P N

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Domain} {X Y P N U V R S : List Site}
    {r B C K : ℝ} {w : Site → ℝ} {M m n : ℕ}

theorem cost_nonneg (hw : ∀ x, 0 ≤ w x) (hb : 0 ≤ B) (X Y P N : List Site) :
    0 ≤ cost w B X Y P N :=
  mul_nonneg (mul_nonneg (pow_nonneg hb _) (price_nonneg hw _)) (price_nonneg hw _)

theorem Estimate.base (e : Estimate ν D w r B M) (x) (hx : x ∈ D.centers) : w x = r :=
  e.near x hx x (D.self x hx)

theorem Estimate.mapped (e : Estimate ν D w r B M) {f : Site → Site} (hf : Choice D f)
    (h : ∀ x ∈ Y, x ∈ D.centers) : price w (Y.map f) = r^Y.length := by
  induction Y with
  | nil => simp
  | cons x Y ih =>
    have hx := h _ List.mem_cons_self
    rw [List.map_cons,price_cons,e.near x hx _ (hf x hx).1,ih (fun y hy =>
      h _ (List.mem_cons_of_mem x hy)),List.length_cons,pow_succ']

theorem Bound.mono (e : Estimate ν D w r B M) (h : Bound ν w B C X Y P N)
    (hl : C ≤ K) : Bound ν w B K X Y P N :=
  LE.le.trans h (mul_le_mul_of_nonneg_right hl (cost_nonneg e.nonneg e.charge ..))

theorem Bound.flip (h : Bound ν w B C X Y P N) : Bound ν w B C Y X N P := by
  unfold Bound cost
  rw [Label.flip ν Y,Nat.add_comm Y.length,mul_right_comm _ (price w N)]
  exact h

theorem Bound.product (hν : IsFreeBoundaryState betaChi ν) (h : Bound ν w B C X Y P N)
    (h' : Bound ν w B C U V R S) {t : ℝ}
    (hc : cost w B X Y P N * cost w B U V R S = t) :
    value ν X Y P N * value ν U V R S ≤ C^2 * t := by
  unfold Bound at h h'
  exact (mul_le_mul h h' (corr_nonneg hν _) ((corr_nonneg hν _).trans h)).trans_eq
    (by rw [← hc]; ring)

theorem base_level (hν : IsFreeBoundaryState betaChi ν) (e : Estimate ν D w r B M)
    (n : ℕ) : Level ν D w B 0 n n.factorial := by
  intro X Y P N hm hn hd hb
  have hx : X = [] := List.length_eq_zero_iff.mp (by omega)
  have hy : Y = [] := List.length_eq_zero_iff.mp (by omega)
  subst X Y
  simp only [List.length_nil,Nat.mul_zero,zero_add] at hb
  have ht := ordinary hν (w := w) P N hb fun x hx y hy =>
    e.pair x (hd.left _ hx) y (hd.right _ hy) (fun h => hd.apart _ hx (h.symm ▸ hy))
  simp only [Bound,value,cost,atSites,doubles,labels_nil,div_one,one_pow,one_mul,
    List.length_nil,Nat.zero_add,pow_zero]
  refine ht.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.factorial_le (by omega : N.length ≤ n)))
    (mul_nonneg (price_nonneg e.nonneg _) (price_nonneg e.nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
end
