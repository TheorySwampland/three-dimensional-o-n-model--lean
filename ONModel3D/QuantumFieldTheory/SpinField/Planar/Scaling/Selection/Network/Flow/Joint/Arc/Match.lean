module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric

/-! Compare the two unnormalized insertions before choosing a
detector. The change of basis and short-period equation are read
on the upper slice only. The same first matrix occurs in both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (sample)
open Magnetic.Print (scaled)
open Change (array)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Family → ℝ}
    {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables} {r : ℕ}

structure Match (s : F.Solvable σ₁ N r o V) (t : H.Solvable σ₂ U r p W)
    {Z : Fin r → MvPowerSeries (Fin r) ℝ} (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (I : Fin r → MvPowerSeries (Fin r) ℝ)
    (D : ∀ M, Matrix (Fin r) (Fin r) (Separated.Quotient Z M))
    (X Y : Family → MvPowerSeries (Fin r) ℝ) (w : Wide) (l : ℕ)
    (C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ) where
  first : ∀ M, Letter.Period.Metric.Change (Fin r) (Separated.Quotient Z M)
  second : ∀ M, Matrix (Fin r) (Fin r) (Separated.Quotient Z M)
  left : ∀ M, Bare s Z I X M (first M).val
  right : ∀ M, Bare t Z I Y M (second M)
  fixed : ∀ M, (first M).val.map (Separated.residue hz) =
    (first 1).val.map (Separated.residue hz)
  period : ∀ M (x : (Fin r → ℝ) → Table.Map F.Tone), AnalyticAt ℝ x 0 →
    x 0 = F.slice o w.width →
    (∀ i, sample Z M (fun z => x z i) = reduce Z M (scaled F X w.val i)) →
    (1 + array Z M ((s.equationAt w).period ∘ x)) ^ l * (first M).val =
      (first M).val * (1 + D M)
  change : ∀ M (x : (Fin r → ℝ) → Space F H), AnalyticAt ℝ x 0 →
    x 0 = base F H o p w.val →
    (∀ i, sample Z M (fun z => x z i) =
      reduce Z M (Sum.elim (scaled F X w.val) (scaled H Y w.val) i)) →
    array Z M (C ∘ x) * (first M).val = second M

variable {s : F.Solvable σ₁ N r o V} {t : H.Solvable σ₂ U r p W}
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0}
    {D : ∀ M, Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {X Y : Family → MvPowerSeries (Fin r) ℝ} {w b : Wide} {l : ℕ}
    {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    (a : Match s t hz I D X Y w l C)

theorem Match.narrow (hb : b.val ≤ w.val)
    (hC : AnalyticAt ℝ C (base F H o p w.val))
    (M : ℕ) {x : (Fin r → ℝ) → Space F H}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = base F H o p b.val)
    (ht : ∀ i, sample Z M (fun z => x z i) =
      reduce Z M (Sum.elim (scaled F X b.val) (scaled H Y b.val) i)) :
    let g := C ∘ widen F H b.val w.val ∘ x
    AnalyticAt ℝ g 0 ∧ array Z M g * (a.first M).val = a.second M ∧
    array Z M (Joint.increment H s b w l ∘ x) * (a.first M).val = (a.first M).val * D M := by
  obtain ⟨hy,hy₀,hu⟩ := wider hx h₀ ht hb s.steady t.steady
  exact ⟨hC.comp_of_eq hy hy₀,a.change M _ hy hy₀ hu,Arc.period s hx h₀ ht hb (a.period M)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
end
