module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration

/-! First choose the desired exponent and the fixed radial
template. Every sufficiently deep odd block then permits one
decay ratio. Only the radius of the parameter ball depends on
the resulting microscopic menu and nonlinear update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Critical Network Network.Flow Network.Flow.Slot
open Calibration.High (Supply)
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace
variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val

open Recovery.Layer.Band.Tree (extent width_extent)

def level (j n : ℕ) := extent j (X.F.long*n - 1)

theorem level_eq {j n : ℕ} (hβ : X.F.period = width j) (hn : 0 < n) :
    (width (level X j n):ℝ) = B^n := by
  have hp := Nat.mul_pos (Nat.pos_of_ne_zero X.F.long_pos) hn
  rw [level,width_extent,Nat.sub_add_cancel hp,Nat.cast_pow,pow_mul,← hβ]
  rfl

def Positive (M j n : ℕ) (K : ℝ) : Prop :=
  let l := level X j n
  ∃ θ ∈ Set.Ioo (0:ℝ) (((width l:ℝ)^(M+1))⁻¹),
    ∀ (r : ℝ), |r| ≤ 1/6 → ∀ J : U →L[ℝ] E,
    (∀ y, X.m.Q (J y) = y) → ‖J‖ ≤ K →
    ∀ (start : ℝ → U → E) (advance : ℝ → E → E),
    HasStrictFDerivAt (Function.uncurry start) (fderiv ℝ (Function.uncurry start) 0) 0 →
    HasStrictFDerivAt (Function.uncurry advance) (fderiv ℝ (Function.uncurry advance) 0) 0 →
    (∀ x, fderiv ℝ (Function.uncurry start) 0 (0,x) = J x) →
    (∀ x, fderiv ℝ (Function.uncurry advance) 0 (0,x) = Shift.lifted (m := X.m) l r n x) →
    start 0 0 = 0 → (∀ᶠ t in 𝓝 (0:ℝ), advance t 0 = 0) →
    ∃ A > (0:ℝ), ∀ R : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ∃ (v : U) (Y : ℕ → E),
      ‖v‖ ≤ A*‖t‖ ∧ (∀ i, ‖Y i‖ ≤ A*‖t‖*θ^i) ∧
      Y 0 = start t v ∧ (∀ i, Y (i+1) = advance t (Y i)) ∧
      ∀ ℓ : U →L[ℝ] ℝ, ‖ℓ‖ ≤ R → 1/2 ≤ 1 + ℓ v

theorem positive {M j : ℕ} {K : ℝ} (hd : (M:ℝ)+4 < d)
    (hβ : X.F.period = width j) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, Positive X M j n K := by
  have ht := realize (P := ℝ) X.m X.large X.radius hd (zero_le_one.trans hK) (Module.finrank ℝ U)
  filter_upwards [ht,eventually_gt_atTop 0] with n hn hn₀
  obtain ⟨θ,hθ,h⟩ := hn
  have hw := level_eq X hβ hn₀
  refine ⟨θ,by rw [hw]; exact hθ,fun r hr J hJ hb start advance hs ha hj he hz h₀ => ?_⟩
  obtain ⟨a,hj',he'⟩ := array X hw hr hJ hK hb
  exact h _ a start advance ⟨hs,ha,fun x => by rw [hj,hj'],fun x => by rw [he,he'],hz,h₀⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
