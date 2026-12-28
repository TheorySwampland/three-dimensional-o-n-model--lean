module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Clock

/-! The distant point is at the integer lattice translate of y.
Factor its actual pairing at any intervening physical distance. The
probe may depend on the lattice and only its weak projection is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame Space wave)
open Detection.Mixing (borel Advances Priced Tested Projection)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N p q : ι → ℕ} {P : Fiber}
    {C D : Frame P l} {K : Family N Detection.Positive.Axial.width}
    {d a b y s t : ℝ} {x v : P.E} {ξ : ℝ → P.E}

variable {r : ι → ℕ} {X : ι → Observable}

theorem split_value {j : ℕ} {i : ι} {F : Observable}
    (h : IsBoundedObservable (F)) (hx : DependsOn (F) (box (r i) : Set Site))
    (hr : r i ≤ p i) (ha : p i < ⌊y * N i⌋₊)
    (hh : 1 ≤ Detection.Positive.size (Detection.Positive.Axial.width j) (N i)) :
    (∫ σ, F σ * shifted N K d y j i σ ∂vacuum) =
      ⟪borel (p i) (F), planeSignal d K (fun i => ⌊y * N i⌋₊ - p i) (j,i)⟫_ℝ := by
  let a := ⌊y * N i⌋₊ - p i
  have hu := cut h hx hr (show 1 ≤ a from Nat.sub_pos_of_lt ha) hh (K j i)
  rw [show p i + a = ⌊y * N i⌋₊ from Nat.add_sub_of_le ha.le] at hu
  change _ = ⟪borel (p i) (F),Detection.Positive.Axial.width j ^ (-d) •
    wave a (Detection.Positive.read _ (K j i))⟫_ℝ
  rw [real_inner_smul_right,← hu,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change F σ * (Detection.Positive.Axial.width j ^ (-d) * _) = _
  rw [mul_left_comm]
  rfl

theorem PointField.mixed (h : PointField C ξ d K)
    (hn : Tendsto N l atTop) (ht : 0 < t) (hy : t < y)
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t))
    (hr : ∀ᶠ i in l, r i ≤ p i) (hx : Priced l r X 1)
    (hw : Projection C (fun i => borel (p i) (X i)) x)
    {A : ℝ} (hv : ∀ᶠ i in l, ‖borel (p i) (X i)‖ ≤ A) :
    Tendsto (pairing X (shifted N K d) y) (atTop.curry l) (𝓝 ⟪x,ξ (y-t)⟫_ℝ) := by
  obtain ⟨ha,hb⟩ := time_order hn hp (radius_limit hn (ht.trans hy)) hy
  refine (weak_signal hw hv (h _ (sub_pos.mpr hy) _ hb)).congr' (eventually_curry_iff.mpr ?_)
  refine .of_forall fun j => ?_
  have hs := Detection.Positive.size_large (Detection.Positive.Axial.width_pos j) hn
  filter_upwards [hr,hx,ha,hs.eventually_ge_atTop 1] with i hi h₁ h₂ h₃
  exact (split_value (K := K) (p := p) (r := r) h₁.1 h₁.2.1 hi h₂ h₃).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
