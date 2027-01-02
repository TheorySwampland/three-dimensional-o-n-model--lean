module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.PhaseSum

/-! Apply the annular functional to the signed phase sum as a whole. The individual slots then recover both the upper and the vacuum symbol without a pointwise interchange of infinite series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Time (Margin extent)
open Flow.Room (Ample)
open QFTInfra.Foundation (Point)
open Real (exp log)
open scoped Topology Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2048

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {δ θ : ℝ} {α u : Wide}

variable (a : Ample F N F.bound) (hf : Flow.Fit F)
    (h : Margin F δ) (s : F.Solvable ι N r o V)
local notation "D₁" => Time.density s h.unit h.arm
local notation "τ₀" => Time.discount F δ

open Chart.Phase (geometric)
open scoped _root_.Ring
variable {P : Type} [Fintype P] [MeasurableSpace P] {S : F.Quantity o (P × Fin r)}
    {s}

def select (F : Frame κ) (I : P → Option (Fin F.ends.count)) :
    (Option (Fin F.ends.count) → ℝ) →L[ℝ] P → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (I i)

omit [Nonempty κ] in
theorem phase (data : s.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1)
    (hS : Time.Flat (Time.discount F δ) S) (I : P → Option (Fin F.ends.count))
    (he : ∀ T n d i,
      Flow.entry d i (Boundary.piece (Time.discount F δ) α n (hS.map T)) =
        total a hf h α (I d) (layer h s α T n (Pi.single i 1))) :
    ∀ᶠ T in 𝓝 o, Boundary.value hS α θ (Boundary.phase s α u T) T =
      (select F I).comp ((bundle a hf h α).comp (Term.value h s α u θ T)) := by
  have hm := (Boundary.phase_analytic s hα).continuousAt.tendsto
  rw [Boundary.phase_zero data hα] at hm
  have hθ : θ ∈ Set.Ioo (0:ℝ) 1 := ⟨h.unit.1.trans ht.1,ht.2⟩
  filter_upwards [hm.eventually (recover_near _ hθ)] with T hv
  refine ContinuousLinearMap.ext fun x => funext fun d => ?_
  have hr := Boundary.value_sum hS α T d h.unit.1 ht.1 hv.1 hv.2
  have hl := Touch.Halo.tested_sum h.unit ht.1 (Term.layer h s α T) hv.1 hv.2
    (total a hf h α (I d))
  have hk (n : ℤ) :
      Boundary.piece (Time.discount F δ) α n (hS.map T) =
        (select F I).comp ((bundle a hf h α).comp (layer h s α T n)) := by
    refine Flow.matrix_ext fun i j => ?_
    erw [he,Flow.entry_apply]
    have hx (b₁ b₂ : DecidableEq (Fin r)) :
        @Pi.single (Fin r) (fun _ => ℝ) (fun _ => inferInstance) b₁ j 1 =
        @Pi.single (Fin r) (fun _ => ℝ) (fun _ => inferInstance) b₂ j 1 := by
      rw [Subsingleton.elim b₁ b₂]
    exact congrArg (fun z => total a hf h α (I i) (layer h s α T n z)) (hx _ _)
  have hh := hr.unique (hl.congr_fun fun n => by rw [hk]; rfl)
  exact congrArg (fun A : (Fin r → ℝ) →L[ℝ] ℝ => A x) hh

theorem tail_phase (data : s.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) :
    ∀ᶠ T in 𝓝 o, Boundary.value (Exterior.tail h s) α θ (Boundary.phase s α u T) T =
      (select F some).comp ((bundle a hf h α).comp (Term.value h s α u θ T)) :=
  phase a hf h data hα ht (Exterior.tail h s) some (tail_entry a hf h s α)

theorem bare_phase (data : s.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) :
    ∀ᶠ T in 𝓝 o, Boundary.value (Exterior.bare h s) α θ (Boundary.phase s α u T) T =
      (select F (fun _ : Fin 1 => none)).comp
        ((bundle a hf h α).comp (Term.value h s α u θ T)) :=
  phase a hf h data hα ht (Exterior.bare h s) (fun _ => none) (bare_entry a hf h s α)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
