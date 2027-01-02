module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Output

/-! A stronger discount changes the two-sided trajectory by an explicit coordinate multiplier. The representative of a forcing term can therefore be reused for the inverse equation at any weaker discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Meet Network Resolve Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Touch.Inverse (trajectory trajectory_matched trajectory_at)
open Move Secant
open scoped Classical Topology _root_.Ring

variable {D E G X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {γ η : ℝ}

set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 8192

local notation "Hist" => Both (D →L[ℝ] E)

theorem orbit_reduced [CompleteSpace G]
    (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo γ 1) :
    ∀ᶠ M : G →L[ℝ] G in 𝓝 1, ∀ A : G →L[ℝ] E,
      (reduce γ η).comp (orbit D η M A) = orbit D γ M A := by
  have hi : η ∈ Set.Ioo (0:ℝ) 1 := ⟨hγ.1.trans hη.1,hη.2⟩
  have hf : γ ∈ Set.Ioc (0:ℝ) 1 := ⟨hγ.1,hγ.2.le⟩
  have hc : γ ∈ Set.Ioo (0:ℝ) η := ⟨hγ.1,hη.1⟩
  filter_upwards [valid (X := D) hγ,valid (X := D) hi] with M hm hn A
  refine ContinuousLinearMap.ext fun R =>
    both_ext (reduce_matched hc (trajectory η M A R)) (trajectory_matched hf M A R) fun t =>
      ContinuousLinearMap.ext fun x => ?_
  have he := (trajectory_at (show η ∈ Set.Ioc (0:ℝ) 1 from ⟨hi.1,hi.2.le⟩)
    hn.1 hn.2.1 hn.2.2 A R t x).trans (trajectory_at hf hm.1 hm.2.1 hm.2.2 A R t x).symm
  rw [ContinuousLinearMap.comp_apply,reduce_read hc,_root_.smul_apply,weight_ratio,mul_smul]
  change weight γ t • unweight η t (trajectory η M A R) x = _
  rw [he,unweight,smul_inv_smul₀ (weight_pos hγ.1 t).ne']

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {α u : Wide} {A : F.Tables → (Fin r → ℝ) →L[ℝ] E}
    {l : Filter ℕ} {w : ℕ → ℝ} {q : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    {R : Family ℕ X (D →L[ℝ] Fin r → ℝ)} {J : Family ℕ X (Both (D →L[ℝ] E))}
    {B : Family ℕ X ((D →L[ℝ] Fin r → ℝ) →L[ℝ] Both (D →L[ℝ] E))}

theorem contour_reduced (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo γ 1)
    (A : F.Tables → (Fin r → ℝ) →L[ℝ] E) :
    ∀ᶠ z in 𝓝 (F.slice o α.width),
      (reduce γ η).comp (contour D s α u η A z) = contour D s α u γ A z := by
  have ht : AnalyticAt ℝ (fun T => 1+Boundary.phase s α u T) o :=
    analyticAt_const.add (Boundary.phase_analytic s hα)
  have hm := ht.continuousAt.tendsto
  rw [Boundary.phase_zero data hα,add_zero] at hm
  have hp := (Flow.Slot.put_analytic o α (F.slice o α.width)).continuousAt.tendsto
  rw [F.put_slice] at hp
  filter_upwards [(hm.comp hp).eventually (orbit_reduced (E := E) D hγ hη)] with z hz
  exact hz (A (F.put o α.width z))

theorem lower_contour [CompleteSpace E]
    (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun j => origin (q j)) l (𝓝 (F.slice o α.width)))
    (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo γ 1)
    (hA : AnalyticAt ℝ A o) (hr : BoundedCoeff l R)
    (hB : Evaluates l w q (contour D s α u η A) B) (hJ : Modulo l w v J (Series.apply B R)) :
    ∃ C, Evaluates l w q (contour D s α u γ A) C ∧
      Modulo l w v (Move.read (reduce γ η) J) (Series.apply C R) := by
  obtain ⟨_,hh⟩ := contour_analytic D data hα hγ hA
  have hC := Evaluates.field hh hq ho hw.zero
  let L : (Hist) →L[ℝ] Hist := reduce γ η
  have hc := ((Evaluates.constant L).compose hB hw.zero).close hC hq ho hw
    (contour_reduced D data hα hγ hη A)
  refine ⟨_,hC,(read_modulo L hw hJ).trans ?_⟩
  exact ((fixed_action L _).symm.trans
    ((chain_apply _ _ _).symm.trans (hc.left (ContinuousLinearMap.id ℝ _) hr))).modulo v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
