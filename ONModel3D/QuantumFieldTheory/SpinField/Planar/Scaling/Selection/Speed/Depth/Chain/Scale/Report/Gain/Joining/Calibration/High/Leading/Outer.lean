module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Bump

/-! Reflection makes each outer test a vector. Its squared norm is a
separated double-word value, hence is bounded for the full sequence of
small translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Filter Stress Critical QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Spherical (Data Hall Smooth)
open Mobius (Inner Outer sphere)
open Mobius.Table (Clean Converges act state value)
open QFTInfra.Foundation (Point)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {δ : ℝ}

local notation "R" => sphere 0 1 one_pos

theorem reflect_clean {X : Mobius.Table} (h : X ∈ Clean (Outer 0 1)) :
    act δ (R) X ∈ Clean (Inner 0 1) := by
  refine Mobius.Table.clean_mono ?_ (Mobius.Table.clean_act (R) h ?_)
  · rintro _ ⟨x,hx,rfl⟩
    exact Mobius.sphere_outer one_pos hx
  exact fun hx => Mobius.outer_ne one_pos hx rfl

theorem reflect (s : Data Q K δ) {X Y : Mobius.Table} (hx : X ∈ Clean (Outer 0 1))
    (hy : Y ∈ Clean (Inner 0 1)) :
    ⟪state K δ (act δ (R) X),state K δ Y⟫ = value K (X*Y) := by
  rw [Mobius.Table.inner_state s.conformal (reflect_clean hx) hy,
    Mobius.Table.act_twice one_pos (fun _ h => Mobius.outer_ne one_pos h) hx]

theorem kernels (hs : Smooth K) : Mobius.Table.Kernels (atTop : Filter ℕ) (fun _ => K) K := by
  intro n i x x₀ hi ht
  exact ((hs n i).continuousOn.continuousAt
    ((Fixed.Construction.isOpen_injective_config n).mem_nhds hi)).tendsto.comp ht

theorem open_outer : IsOpen (Outer 0 1) :=
  isOpen_lt continuous_const (OrderedPhase.Flat.continuous_radius.comp (continuous_sub_right _))

theorem bound (s : Data Q K δ) (hs : Smooth K) {X : ℕ → Mobius.Table} {x : Mobius.Table}
    (hx : Converges atTop X x (Outer 0 1)) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ‖state K δ (act δ (R) (X n))‖ ≤ C := by
  have hr := hx.act (Δ := δ) (R) (fun h => Mobius.outer_ne one_pos h rfl)
  have hd : Disjoint (Outer 0 1) ((R).map '' (Outer 0 1)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ho ⟨y,hy,rfl⟩
    exact (Mobius.sphere_outer one_pos hy).2.not_ge (le_of_lt ho)
  have hk := Mobius.Table.symmetric s.conformal
  have ht := (hx.mul hr hd).value (kernels hs) (fun _ => hk) hk
  let D := value K (x * act δ (R) x)
  refine ⟨|D|+1,by positivity,?_⟩
  filter_upwards [ht.eventually_le_const (show D < |D|+1 from
    (le_abs_self _).trans_lt (lt_add_one _)),hx.eventually (Set.Subset.refl _) open_outer]
    with n hn he
  rw [← reflect s he (reflect_clean he),real_inner_self_eq_norm_sq] at hn
  nlinarith [abs_nonneg D]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
