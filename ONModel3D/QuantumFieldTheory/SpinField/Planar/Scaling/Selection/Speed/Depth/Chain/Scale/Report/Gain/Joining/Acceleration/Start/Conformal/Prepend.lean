module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Change

/-! Reading the first slot as a volume density and the other slots as primaries gives a single configuration to which the chart comparison applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

open Spherical
open Spherical.Atlas (change north north_norm openDomain factorAt)
open Spherical.Mixed (scale compose scale_compose)
open Selection.Letter.Period.Magnetic.Short (Cloud)
open Planar.Recovery.Letter.Restart.Symmetry (Signed point)
open QFTInfra.Foundation (Point)
open UniqueCFT (specialMap specialDenom sqLength)
open UniqueCFT.Kelvin (inv inv_inv)
open Finset Filter
open scoped Topology

variable {q : ℕ} {J : Type} [CommRing J] {K : Cloud q → J} {C : Fin q → ℝ → J}
    {x : Cloud q} {z z' : Atlas.Space}

variable [Algebra ℝ J]

def prepend (K : Cloud q → Point 2 → J) (x : Cloud (q+1)) :=
  K (fun i => x i.succ) (x 0)

def volumeLeg (q : ℕ) (χ : ℝ → J) : Fin (q+1) → ℝ → J :=
  Fin.cons (fun t => algebraMap ℝ J (t^3)) (fun _ => χ)

theorem split_config (x : Cloud (q+1)) :
    (Fin.cons (x 0) (fun i => x i.succ) : Cloud (q+1)) = x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem split_apply (f : Point 2 → Point 2) (x : Cloud q) (y : Point 2) :
    f ∘ (Fin.cons y x : Cloud (q+1)) = (Fin.cons (f y) (f ∘ x) : Cloud (q+1)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem volume_product (χ : ℝ → J) (d : Fin (q+1) → ℝ) (k : J) :
    (∏ i, volumeLeg q χ i (d i)) * k = d 0 ^ 3 • ((∏ i : Fin q, χ (d i.succ)) * k) := by
  simp only [volumeLeg,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc,Algebra.smul_def]

variable {L : Cloud q → Point 2 → J} {χ : ℝ → J}

theorem prepend_rule (ho : χ 1 = 1) (hm : ∀ a b, 0 < a → 0 < b → χ (a*b) = χ a * χ b)
    (ht : ∀ {x : Cloud q} {y}, Function.Injective (Fin.cons y x : Cloud (q+1)) →
      ∀ t : Point 2, L (fun i => x i + t) (y+t) = L x y)
    (hr : ∀ {x : Cloud q} {y}, Function.Injective (Fin.cons y x : Cloud (q+1)) →
      L (point signAxis ∘ x) (point signAxis y) = L x y)
    (hd : ∀ {x : Cloud q} {y}, Function.Injective (Fin.cons y x : Cloud (q+1)) →
      ∀ d : Critical.Spacing, d.val^3 • (χ d.val ^ q * L (d.val • x) (d.val • y)) = L x y)
    (hs : ∀ {x : Cloud q} {y}, Function.Injective (Fin.cons y x : Cloud (q+1)) →
      ∀ b, 0 < specialDenom b y → (∀ i, 0 < specialDenom b (x i)) →
      (specialDenom b y)⁻¹ ^ 3 • ((∏ i, χ (specialDenom b (x i))⁻¹) *
        L (specialMap b ∘ x) (specialMap b y)) = L x y) :
    Rule (prepend L) (volumeLeg q χ) where
  one i := by
    refine Fin.cases ?_ (fun _ => ho) i
    change algebraMap ℝ J (1 ^ 3) = 1
    rw [one_pow,map_one]
  mul i := by
    refine Fin.cases ?_ (fun _ => hm) i
    intro a b _ _
    change algebraMap ℝ J ((a*b)^3) = algebraMap ℝ J (a^3) * algebraMap ℝ J (b^3)
    rw [mul_pow,map_mul]
  shift {x} hx t := ht (x := fun i => x i.succ) (y := x 0) (by rw [split_config]; exact hx) t
  cube {x} hx := hr (x := fun i => x i.succ) (y := x 0) (by rw [split_config]; exact hx)
  dilation {x} hx d := by
    rw [volume_product,prod_const,card_univ,Fintype.card_fin]
    exact hd (x := fun i => x i.succ) (y := x 0) (by rw [split_config]; exact hx) d
  special {x} hx b hb := by
    rw [volume_product]
    exact hs (x := fun i => x i.succ) (y := x 0) (by rw [split_config]; exact hx) b (hb 0) (fun i => hb i.succ)

theorem prepend_change [TopologicalSpace J] [ContinuousMul J] [T2Space J]
    [ContinuousSMul ℝ J] (h : Rule (prepend L) (volumeLeg q χ))
    (hc : ∀ d, 0 < d → ContinuousAt χ d)
    (hk : ∀ x, Function.Injective x → ContinuousAt (prepend L) x)
    (hz : ‖z‖ = 1) (hw : ‖z'‖ = 1) {y : Point 2}
    (hx : Function.Injective (Fin.cons y x : Cloud (q+1)))
    (ha : ∀ i, x i ∈ openDomain z z') (hy : y ∈ openDomain z z') :
    (scale z z' y).val^3 • ((∏ i, χ (scale z z' (x i)).val) *
      L (change z z' ∘ x) (change z z' y)) = L x y := by
  have hv (i : Fin (q+1)) : ∀ d, 0 < d → ContinuousAt (volumeLeg q χ i) d := by
    refine Fin.cases ?_ (fun _ => hc) i
    intro d _
    change ContinuousAt (fun t : ℝ => algebraMap ℝ J (t^3)) d
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (continuousAt_id.pow 3).smul continuousAt_const
  have hh : ∀ i, (Fin.cons y x : Cloud (q+1)) i ∈ openDomain z z' :=
    fun i => Fin.cases hy ha i
  have he := h.change hv hk hz hw hx hh
  rw [volume_product,split_apply] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
