module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Dominated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover a bounded local magnetic reading on the original
thermal spins, then recover pairs of local events simultaneously
under the independent and diagonal couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery (location)
open Recovery.Plane.Transport
open Recovery.Plane.Contact (observed region mixed_event visible both diag fst_map snd_map)
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Cell (information information_le)
open Recovery.Block.Joint (clip unit_memLp indicator_mem)
open Recovery.Block.Union.Extend (Match)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))

    (hS : IsRawField S) {U V : Set (Point 2)}

include r hS in
theorem approximate {U : Set (Point 2)} {X : Field 2 → ℝ}
    (hx : Measurable[info U] X) (hX : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    ∃ W : ℕ → Config → ℝ, (∀ n, Measurable[information (location (a n) ⁻¹' U)] (W n)) ∧
      (∀ n σ, W n σ ∈ Set.Icc (0:ℝ) 1) ∧
      Match ρ (fun n ξ => W n (π n ξ)) (X ∘ G) := by
  let T (n : ℕ) := {w : Config → ℝ // Measurable[information (location (a n) ⁻¹' U)] w ∧
    ∀ σ, w σ ∈ Set.Icc (0:ℝ) 1}
  have hne (n : ℕ) : Nonempty (T n) :=
    ⟨⟨fun _ => 0,measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩
  let err (n : ℕ) (w : T n) := ∫ ξ, (w.val (π n ξ) - X (G ξ))^2 ∂ρ
  have hall (n : ℕ) : ∃ w : T n, err n w < (⨅ v, err n v) + 1 / (n + 1 : ℝ) :=
    let _ := hne n
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose W hW using hall
  refine ⟨fun n => (W n).val,fun n => (W n).property.1,fun n => (W n).property.2,?_⟩
  have hm := unit_memLp (τ := μ.toMeasure) (hx.mono (info_le U) le_rfl) hX
  have htG : MeasurePreserving G ρ μ.toMeasure := r.field
  let F n := field S (fun _ => z n) (a n)
  have hF (n) : Measurable (F n) := (lattice_scaled hS (fun _ => z n) (a n)).1
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ =>
    he.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε he
  have hd : 0 < ε/8 := by positivity
  obtain ⟨Y,hY,hy⟩ := Recovery.Strong.Exterior.dense μ hx hm hd
  have hmY := hY.memLp μ.toMeasure
  have htY := hY.converges (F := fun n => F n ∘ π n) (fun n => (hF n).comp (r.mesh n).measurable) r.field.measurable r.limit
  have heY := Recovery.Strong.Extension.transport htG hmY hm
  simp_rw [← sq_abs (X _ - Y _), abs_sub_comm (X _) (Y _), sq_abs] at hy
  have hl (n) : Measurable[information (location (a n) ⁻¹' U)] (Y ∘ F n) :=
    Recovery.Cell.measurable_local (hY.continuous.measurable.comp (hF n))
      (Recovery.Strong.Magnetic.local_lattice hS (fun _ => z n) (a n) hY.measurable)
  let V (n : ℕ) : T n := ⟨fun σ => max 0 (min 1 (Y (F n σ))),
    measurable_const.max (measurable_const.min (hl n)),
    fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
  have ht' : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [htY.eventually_lt_const hd,ht'.eventually_lt_const hd] with n hn hn'
  have hu := hY.memLp (ρ.map (F n ∘ π n)) |>.comp_measurePreserving
    (show MeasurePreserving (F n ∘ π n) ρ _ from ⟨(hF n).comp (r.mesh n).measurable,rfl⟩)
  have hv := hm.comp_measurePreserving htG
  have hq := Recovery.Strong.Coupling.chain hu (hmY.comp_measurePreserving htG) hv hv
  simp only [Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0),
    integral_zero,add_zero] at hq hn
  have htV : err n (V n) ≤ ∫ ξ, (Y (F n (π n ξ)) - X (G ξ))^2 ∂ρ :=
    integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hu.sub hv).integrable_sq
      (.of_forall fun _ => clip (hX _) _)
  have hi := ciInf_le (f := err n) ⟨0,by
    rintro _ ⟨w,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _⟩ (V n)
  refine (hW n).trans ?_
  refine lt_of_le_of_lt (add_le_add (hi.trans (htV.trans hq)) le_rfl) ?_
  rw [heY]
  linarith only [hn,hn',hy,he]

include r in
theorem observed_le
    (U V : Set (Point 2)) (n : ℕ) : observed a π U V n ≤ mΞ.prod mΞ :=
  pulled_le ((r.mesh n).prod (r.mesh n))
    (sup_le_sup (MeasurableSpace.comap_mono (information_le _))
      (MeasurableSpace.comap_mono (information_le _)))

include r hS

theorem recorded {D : ℕ → MeasurableSpace (Ξ × Ξ)} (hd : ∀ n, D n ≤ mΞ.prod mΞ)
    {p : Ξ × Ξ → Ξ} (h : MeasurePreserving p (ρ.prod ρ) ρ)
    (h' : MeasurePreserving p (diag ρ) ρ)
    (hp : ∀ n, @Measurable _ _ (D n) (region a U n) (π n ∘ p)) :
    @Measurable _ _ (visible (MeasurePreserving.id (both ρ)) hd) (info U) (G ∘ p) := by
  intro s hs
  obtain ⟨W,hw,hW,ht⟩ := approximate r hS (measurable_const.indicator hs) (indicator_mem s)
  apply mixed_event h h' hd (r.field.measurable (info_le U s hs))
    (W := fun n => W n ∘ π n) (fun n => (hw n).comp (hp n)) (fun n _ => hW n _)

  have heq : (G ⁻¹' s).indicator (fun _ => (1:ℝ)) = s.indicator (fun _ => (1:ℝ)) ∘ G := by
    funext ξ
    by_cases hξ : G ξ ∈ s <;> simp [hξ]
  refine ⟨unit_memLp (measurable_const.indicator (r.field.measurable (info_le U s hs)))
    (indicator_mem _),fun n => unit_memLp
      (((hw n).mono (information_le _) le_rfl).comp (r.mesh n).measurable)
      (fun _ => hW n _),?_⟩
  rw [heq]
  exact ht

theorem observed_pair :
    @Measurable _ _ (visible (MeasurePreserving.id (both ρ)) (observed_le r U V))
      ((info U).prod (info V)) (Prod.map G G) := by
  have hp (n : ℕ) : @Measurable _ _ (observed a π U V n) ((region a U n).prod (region a V n))
      (Prod.map (π n) (π n)) := comap_measurable _
  exact (recorded r hS _ measurePreserving_fst fst_map
    (fun n => measurable_fst.comp (hp n))).prodMk
    (recorded r hS _ measurePreserving_snd snd_map (fun n => measurable_snd.comp (hp n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint
end
