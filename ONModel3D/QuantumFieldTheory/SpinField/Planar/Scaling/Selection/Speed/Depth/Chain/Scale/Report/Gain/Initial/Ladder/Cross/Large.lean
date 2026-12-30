module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Weak

/-! When the coarse rows are too large, first regroup the finer
report alone. On this intermediate mesh the coarse rows are close
to private noise and can be added before a second regrouping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction
open Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (grouped combine combine_assoc)
open Recovery.Letter (Sensor)
open Recovery.Letter.Sensor (noise)
open Recovery.Letter.Piece (Heights Row Vector)
open Recovery.Letter.Quantize (Plan)
open UniqueCFT.Report (Law)
open Split (symbol Frozen chunk)
local notation "Ω" => SpinConfiguration 2

variable {ν : Mesh.Grid.Law} {δ ε m : ℝ} {q r k g n L M : ℕ} {c : Site}

def Weak (ν : Mesh.Grid.Law) (q n : ℕ) (m δ : ℝ) (k : ℕ) : Prop :=
  ∀ {r : ℕ} (hr : r = width k * n)
    {H : Type} [MeasurableSpace H] (P : Plan H (volume : Measure (Heights q)))
    (w : Site → H) (c : Site) (L : ℕ) (V : Finset Site),
    (chunk P ν c L hr m w).Close (noise (symbol P.size 0) c L) V δ

variable {H : Type} [MeasurableSpace H] {Y : Plan H (volume : Measure (Heights q))}

theorem cast_grid (Y : Plan H (volume : Measure (Heights q))) [Fintype H]
    [MeasurableSingletonClass H] (ν : Mesh.Grid.Law) (c : Site) (r : ℕ) (m : ℝ) (h : L = M) :
    Same (castWidth (Draw.grid Y ν c L r m) h) (Draw.grid Y ν c M r m) := by
  subst M
  exact Same.refl _

private theorem masked_noise {A B : Type} [Fintype A] [Fintype B] (a : Law A)
    (U : Set Site) (P : Sensor B c L) : Same P ((masked (noise a c L) a U).pair P) := by
  intro i
  have he (σ : Ω) : (masked (noise a c L) a U).read σ i = a := by
    by_cases hi : i ∈ U
    · exact masked_in _ _ hi σ
    · exact masked_out _ _ hi σ
  simp only [Sensor.pair,he]
  exact Matching.noise_left _ a

variable [Fintype H] [MeasurableSingletonClass H]
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

set_option synthInstance.maxSize 512 in
theorem large (hν : IsFreeBoundaryState betaChi ν) (t : Tolerance ε) (V : Regroup (ε/2))
    (s : Tolerance V.δ) (W : Regroup (V.δ/2)) (hk : V.start ≤ k) (hg : W.start ≤ g)
    (hr : r = width k * n) (hw : Weak ν q n m s.δ k) (hy : Frozen Y ν r m t.δ)
    (T : Sensor A c L) (ht : Everywhere T W.δ) (U : Set Site)
    (a : Law (Y.Alphabet (Row q r × Fin 2))) :
    Everywhere ((masked (Draw.grid Y ν c (combine (combine k g) L) r m) a U).pair
      (grouped T (combine k g))) ε := by
  let e := (combine_assoc k g L).symm
  have hz := W.result g hg ht
  have he : Everywhere ((masked (Draw.grid Y ν c (combine k (combine g L)) r m) a U).pair
      (grouped (grouped T g) k)) ε := by
    refine Split.lift_grid hν t V hk hr hy U a (grouped T g) (fun w => ?_)
    let b := symbol Y.size (0 : Vector q n)
    exact ⟨b,s.left (masked_close s.positive.le (hw hr Y w c (combine g L)) b (children k U))
      ((masked_noise b (children k U) (grouped T g)).everywhere hz)⟩
  have h₁ := (cast_grid Y ν c r m e).mask a a U
  have h₂ := (same_group_group T k g rfl e).symm
  exact (h₁.pair h₂).everywhere (he.cast (e := e))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross
end
