module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Terminal.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Stronger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Tone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Generator
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section

/-! A measured graph and its companion at a stronger width have
the same unweighted value on the active set, and vanish on the
same exterior. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology

variable {κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {α β C D : ℝ} {A w : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ}
    {v u : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {r : ℕ → F.Tone → ℝ} {z z' : ℕ → Table.Map F.Tone}

theorem inverse_widen (F : Flow.Frame κ) (α β : ℝ) (t : F.Tone) :
    Real.exp (-(β-α) * F.size t) * (load F α t)⁻¹ = (load F β t)⁻¹ := by
  refine mul_left_cancel₀ (load_pos F β t).ne' ?_
  have he : load F β t * Real.exp (-(β-α) * F.size t) = load F α t :=
    F.load_tone α β t
  rw [← mul_assoc,he,mul_inv_cancel₀ (load_pos F α t).ne',mul_inv_cancel₀ (load_pos F β t).ne']

theorem Records.widen (h : Records l F α A r z) (h' : Records l F β A r z') (hle : α ≤ β) :
    ∀ᶠ s in l, F.widen α β (z s) = z' s := by
  filter_upwards [h.active,h.zero,h'.active,h'.zero] with s ha hz hb hz'
  refine Table.ext fun t => ?_
  rw [Flow.Frame.widen,Table.relax_apply_of_le _ _ _ hle]
  dsimp only
  rcases le_or_gt (F.size t) (A s) with ht | ht
  · rw [ha t ht,hb t ht,← mul_assoc,inverse_widen]
  · have he : z s t = 0 := hz t ht
    have he' : z' s t = 0 := hz' t ht
    dsimp only at he he'
    rw [he,he',mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

/-! The graph threshold gives enough depth at both widths. After
a fixed degree is chosen the two assemblies agree everywhere,
including points outside the cutoff. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology

variable {κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {α β C D : ℝ} {A w : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ}
    {v u : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {r : ℕ → F.Tone → ℝ} {z z' : ℕ → Table.Map F.Tone}

theorem Matches.current (h : Matches l (chart F) A N (weigh F α p) v C)
    (hw : Room l w A N) (z : ℕ → Table.Map F.Tone) (i : ℕ) (hi : i ≠ 0) :
    ∀ᶠ s in l, ∀ (y : Fin i → X) (t : F.Tone),
      Magnetic.raw (chart F) z A N v s i y t =
        if F.size t ≤ A s then (load F α t)⁻¹ * p s (N s) t i y else 0 := by
  filter_upwards [h i,hw.depths (max C 1) (le_max_right _ _)] with s hs hd y t
  have he := ((chart F).degree X i).project (A s) t (v s (N s) i)
  rw [show ((chart F).degree X i).size t = F.size t from rfl] at he
  rw [Magnetic.raw_pos _ _ _ _ _ _ hi]
  by_cases ht : F.size t ≤ A s
  · have ha : Meet.Weight.start C (F.size t) ≤ N s :=
      (later (F.size_nonneg t) (le_max_left C 1)).trans
        ((start_mono (le_max_right C 1) ht).trans hd)
    rw [ite_eq_left ht,hs t ht _ (Finset.mem_Icc.mpr ⟨ha,le_rfl⟩)] at he
    rw [ite_eq_left ht]
    exact congrArg (fun q => q y) he
  · rw [ite_eq_right ht] at he
    rw [ite_eq_right ht]
    exact congrArg (fun q => q y) he

theorem Matches.widen (h : Matches l (chart F) A N (weigh F α p) v C)
    (h' : Matches l (chart F) A N (weigh F β p) u D) (hw : Room l w A N)
    (hz : Records l F α A r z) (hz' : Records l F β A r z') (hle : α ≤ β) (i : ℕ) :
    ∀ᶠ s in l, ∀ y, F.widen α β (Magnetic.raw (chart F) z A N v s i y) =
      Magnetic.raw (chart F) z' A N u s i y := by
  by_cases hi : i = 0
  · subst i
    filter_upwards [hz.widen hz' hle] with s hs y
    exact hs
  filter_upwards [h.current hw z i hi,h'.current hw z' i hi] with s ha hb y
  refine Table.ext fun t => ?_
  rw [Flow.Frame.widen,Table.relax_apply_of_le _ _ _ hle]
  dsimp only
  rw [ha y t,hb y t]
  by_cases ht : F.size t ≤ A s
  · rw [ite_eq_left ht,ite_eq_left ht,← mul_assoc,inverse_widen]
  · rw [ite_eq_right ht,ite_eq_right ht,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

/-! Observations of the same graph at two widths provide the
stronger table for the analytic insertion. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring


open Module Meet.Weight

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {α β : Flow.Wide} {C D : ℝ} {A w : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ}
    {v u : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {r : ℕ → F.Tone → ℝ} {z z' : ℕ → Table.Map F.Tone}
    {j : ℕ} {b : Basis (Fin j) ℝ X} {f : Fin j → MvPowerSeries (Fin j) ℂ}
    {Z : X → Table.Map F.Tone} {Λ H : Type*} [NormedAddCommGroup H] {h : X → H}
    {read : Λ → X} {step : Λ → Λ} {d : ℕ → X} {g : Family ℕ X X}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem Stronger.of_matches
    (ho : Flow.Steady F.cost F.period_pos o V) (hle : α.val ≤ β.val)
    (h₁ : Layer.Matches l (Layer.chart F) A N (Layer.weigh F α.val p) v C)
    (h₂ : Layer.Matches l (Layer.chart F) A N (Layer.weigh F β.val p) u D)
    (hw : Room l w A N)
    (hz : Layer.Records l F α.val A r z) (hz' : Layer.Records l F β.val A r z')
    (h₀ : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i k, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv k (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (he : Z 0 = F.slice o α.width)
    (ha : Residue.Observations l b f w h Z read step (Magnetic.raw (Layer.chart F) z A N v) g)
    (hb : Move.Adjacent l w d (Magnetic.raw (Layer.chart F) z A N v)) :
    Stronger l w d (F.widen α.val β.val) (F.slice o α.width) (F.slice o β.width)
      (Magnetic.raw (Layer.chart F) z' A N u) (Magnetic.raw (Layer.chart F) z A N v) := by
  have hl := (ha.finite.first h₀ hf hZ 0).1
  rw [he] at hl
  exact ⟨F.slice_widen ho α β hle,h₁.widen h₂ hw hz hz' hle,ha.bounded,hl,hb⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! The force ideal is preserved under the constant attached to
each wider table coordinate. Work over the same real chart before
passing to its complex formal series. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology Ring


open UniqueCFT.Rigidity.Approx (taylor series coeff_taylor)
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open Letter.Period.Magnetic.Print (scaled)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem scalar_factor {f : (ι → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) (c : ℝ) :
    scalar (fun z => c * f z) = c • scalar f := by
  have he : taylor (series (fun z => c * f z)) = c • taylor (series f) := by
    apply MvPowerSeries.ext
    intro d
    rw [MvPowerSeries.coeff_smul,coeff_taylor _ (d := d) rfl,coeff_taylor _ (d := d) rfl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : ContDiffAt ℝ d.degree f 0 := hf.contDiffAt
    change series (fun z => c • f z) d.degree (UniqueCFT.Rigidity.Approx.letter j) = _
    rw [series,series,iteratedFDeriv_const_smul_apply' hd,smul_comm]
    rfl
  change complexSeries ι (taylor (series (fun z => c * f z))) =
    c • complexSeries ι (taylor (series f))
  rw [he,map_smul]

theorem widen_ideal {F : Flow.Frame κ} {P : Flow.Family → MvPowerSeries ι ℝ}
    {f : ι → MvPowerSeries ι ℂ} {Y : (ι → ℝ) → Table.Map F.Tone}
    {α β : ℝ} (hα : α ≤ β) (hY : AnalyticAt ℝ Y 0)
    (hI : ∀ t, complexSeries ι (scaled F P α t) - scalar (fun y => Y y t) ∈ forceIdeal f)
    (t : F.Tone) :
    complexSeries ι (scaled F P β t) - scalar (fun y => (F.widen α β ∘ Y) y t) ∈ forceIdeal f := by
  let c := Real.exp (-(β-α)*F.size t)
  have he : scaled F P β t = c • scaled F P α t := by
    rw [scaled,scaled,Algebra.smul_def,← mul_assoc,← map_mul]
    rw [show c * (Layer.load F α t)⁻¹ = (Layer.load F β t)⁻¹ from Layer.inverse_widen F α β t]
  have hy : AnalyticAt ℝ (fun y => Y y t) 0 := ((Table.eval t).analyticAt _).comp hY
  have hv : (fun y => (F.widen α β ∘ Y) y t) = (fun y => c * Y y t) :=
    funext fun y => Table.relax_apply_of_le _ _ _ hα (Y y) t
  rw [he,hv,map_smul,scalar_factor hy c,← smul_sub,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (hI t)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
