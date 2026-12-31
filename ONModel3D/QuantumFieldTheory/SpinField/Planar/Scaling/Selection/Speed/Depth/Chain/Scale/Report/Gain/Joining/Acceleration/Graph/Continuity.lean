module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template

/-! Translations of a fixed finite interior table converge in
the radial Hilbert norm. The two factors in a norm calculation
remain disjoint after inversion across the unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Filter
open scoped Topology

open Network Mobius
open Mobius.Table (Clean Converges act state inner_state zoom zoom_zero stretch stretch_stretch)
open QFTInfra.Foundation (Point radius)
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius)
open scoped InnerProductSpace
variable {K : Kernel 2} {Δ : ℝ} {X Y : Mobius.Table} {ι : Type} {l : Filter ι} {T S : ι → Mobius.Table}

theorem open_inner : IsOpen (Inner 0 1) := by
  exact isOpen_ne_fun continuous_id continuous_const |>.inter
    (isOpen_lt (OrderedPhase.Flat.continuous_radius.comp (continuous_sub_right _)) continuous_const)

open QFTInfra.CFT QFTInfra.Foundation in
theorem action {V : Set (Point 2)} (hT : Converges l T X V) (h : Motion) (hp : h.pole ∉ V) :
    Converges l (fun a => Table.act Δ h (T a)) (Table.act Δ h X) (h.map '' V) := by
  have hne {x : Point 2} (hx : x ∈ V) : x ≠ h.pole := fun he => hp (he ▸ hx)
  refine hT.push (f := fun _ => h.map) (u := fun _ x => h.weight x^Δ) (fun x₀ hx₀ x hx => ?_)
    fun x hx y hy he => Motion.injective (hne hx) (hne hy) he
  have hsub : ContinuousAt (fun y : Point 2 => y - h.pole) x₀ := (continuous_sub_right _).continuousAt
  have hr : ContinuousAt (fun y : Point 2 => QFTInfra.Foundation.radius (y - h.pole)) x₀ :=
    (OrderedPhase.Flat.continuous_radius.comp (continuous_sub_right _)).continuousAt
  constructor
  · have hc : ContinuousAt h.map x₀ := by
      have hv : Continuous fun v : Point 2 => h.base + h.scale • h.frame.mulVec v := by fun_prop
      have hi : ContinuousAt (fun y : Point 2 => inversion (y - h.pole)) x₀ :=
        ContinuousAt.comp (f := fun y : Point 2 => y - h.pole)
          (Stress.Insertion.Radial.inv_continuousAt (sub_ne_zero.mpr (hne hx₀))) hsub
      exact ContinuousAt.comp (f := fun y : Point 2 => inversion (y - h.pole)) hv.continuousAt hi
    exact hc.tendsto.comp hx
  · have hc : ContinuousAt (fun y => h.weight y^Δ) x₀ := by
      refine ContinuousAt.rpow_const ?_ (Or.inl (Motion.weight_pos (hne hx₀)).ne')
      exact continuousAt_const.div (hr.pow 2) (pow_ne_zero 2 (Motion.offset (hne hx₀)).ne')
    exact hc.tendsto.comp hx

theorem paired_limit (h : Thermal.Dose.Leg.Geometry K Δ)
    (ht : Converges l T X (Inner 0 1)) (hs : Converges l S Y (Inner 0 1)) :
    Tendsto (fun n => ⟪state K Δ (T n),state K Δ (S n)⟫_ℝ) l
      (𝓝 ⟪state K Δ X,state K Δ Y⟫_ℝ) := by
  have hd : Disjoint ((sphere 0 1 one_pos).map '' Inner 0 1) (Inner 0 1) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ hy
    have he : (1:ℝ) < QFTInfra.Foundation.radius ((sphere 0 1 one_pos).map x - 0) := sphere_inner one_pos hx
    exact he.not_ge hy.2.le
  have hu := action (Δ := Δ) ht (sphere 0 1 one_pos) (fun hx => hx.1 rfl)
  have hh := Mobius.Table.symmetric h.conformal
  rw [inner_state h.conformal ht.clean hs.clean]
  refine ((hu.mul hs hd).value (K := fun _ => K) ?_ (fun _ => hh) hh).congr' ?_
  · exact fun n i _ y hi hx => (h.continuous n i y hi).tendsto.comp hx
  filter_upwards [ht.eventually Set.Subset.rfl open_inner,hs.eventually Set.Subset.rfl open_inner]
    with n hn hn' using (inner_state h.conformal hn hn').symm

theorem state_limit (h : Thermal.Dose.Leg.Geometry K Δ)
    (ht : Converges l T X (Inner 0 1)) :
    Tendsto (fun n => state K Δ (T n)) l (𝓝 (state K Δ X)) := by
  have hu := paired_limit h ht ht
  have hv := paired_limit h ht (Converges.const ht.clean)
  have hh := (hu.sub (hv.const_mul 2)).add_const ⟪state K Δ X,state K Δ X⟫_ℝ
  rw [show ∀ a : ℝ, a - 2*a + a = 0 by intro a; ring] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr := hh.sqrt
  simp only [real_inner_self_eq_norm_sq,← norm_sub_sq_real,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] at hr
  exact hr

theorem translated (hx : X ∈ Clean (Inner 0 1)) :
    Converges (𝓝 (0:Point 2)) (fun z => zoom Δ z 1 X) X (Inner 0 1) := by
  have ht := (Converges.const (l := 𝓝 (0:Point 2)) hx).zoom
    (tendsto_id (α := Point 2) (x := 𝓝 0)) (tendsto_const_nhds (x := (1:ℝ)))
      (tendsto_const_nhds (x := Δ)) one_pos
  simpa only [zoom_zero,Flow.stretch_one,id_eq,zero_add,one_smul,Set.image_id'] using ht

theorem continuous_state (h : Thermal.Dose.Leg.Geometry K Δ)
    (hx : X ∈ Clean (Inner 0 1)) :
    ContinuousAt (fun z => state K Δ (zoom Δ z 1 X)) 0 := by
  unfold ContinuousAt
  rw [tendsto_nhds_iff_seq_tendsto]
  intro u hu
  have ht := (Converges.const (l := atTop (α := ℕ)) hx).zoom hu
    (tendsto_const_nhds (x := (1:ℝ))) (tendsto_const_nhds (x := Δ)) one_pos
  simp only [zero_add,one_smul,Set.image_id'] at ht
  exact state_limit h ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
