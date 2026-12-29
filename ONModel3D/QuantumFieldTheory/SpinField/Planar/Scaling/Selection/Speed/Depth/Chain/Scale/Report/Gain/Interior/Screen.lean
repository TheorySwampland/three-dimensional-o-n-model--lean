module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Visibility
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Visibility
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional separation for a finite, moving pair of actual layers.
The remote observable is given only on the outer region of the fine
box and is charged in its own second moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Filter MeasureTheory NonGaussian Reference
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (word combine)
open Recovery.Letter (Word)
open Meet.Reading.Orbit.Insertion
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Fixed.Gap.Report (Test)

private theorem smaller {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u v s : MeasurableSpace Ω}
    (hs : s ≤ v) (hv : v ≤ u) (hu : u ≤ m)
    {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    (∫ x, |(μ[F | v]) x - (μ[F | s]) x|^2 ∂μ) ≤
      ∫ x, |(μ[F | u]) x - (μ[F | s]) x|^2 ∂μ := by
  have hx : MemLp (μ[F | u]) 2 μ := hF.condExp one_le_two
  have hy : MemLp (μ[F | s]) 2 μ := hF.condExp one_le_two
  have he := @Recovery.Strong.Extension.contraction Ω m μ
    (μ[F | u]) (μ[F | s]) _ v hx hy
  rw [condExp_of_stronglyMeasurable (hv.trans hu)
    (stronglyMeasurable_condExp.mono hs) integrable_condExp] at he
  simp only [sq_abs]
  refine (integral_congr_ae ?_).trans_le he
  filter_upwards [condExp_condExp_of_le (μ := μ) (f := F) hv hu] with x hx
  rw [hx]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {r k m n s : ℕ} {K : Channel (width r) A}

private theorem outer_measurable
    (g : (↥(box (combine s r) \ box (combine n r)) → A) → ℝ) :
    Measurable[MeasurableSpace.comap (extended (A := A) (H := A) r n s s) inferInstance]
      (fun x => g ((box (combine s r) \ box (combine n r)).restrict x.1)) := by
  have hm : Measurable (g ∘ readShell (A := A) n s r) := measurable_of_finite _
  have ht := hm.comp (comap_measurable (m := inferInstance)
    (extended (H := A) (A := A) r n s s)).snd
  exact (show (fun x => g ((box (combine s r) \ box (combine n r)).restrict x.1)) =
    (g ∘ readShell (A := A) n s r) ∘ Prod.snd ∘ extended (H := A) (A := A) r n s s
    from funext fun x => congrArg g (readShell_eq n s r x.1).symm).symm ▸ ht

private theorem square (hc : Meet.Mixing.Interior K) (q : Letters A) (V : Finset Site)
    (g : (↥V → A) → ℝ) :
    Real.sqrt (∫ x, (g (V.restrict x.1))^2 ∂paired hc q) = Meet.Mixing.second q V g := by
  let G := fun z : Site → A => (g (V.restrict z))^2
  have hG : Measurable G :=
    (measurable_of_finite (fun u => g u ^ 2)).comp (Finset.measurable_restrict V)
  have he := integral_map (μ := paired hc q) (first hc q).measurable.aemeasurable hG.aestronglyMeasurable
  rw [(first hc q).map_eq] at he
  exact congrArg Real.sqrt (he.symm.trans (Meet.Bulk.cylinder q (fun u => g u ^ 2)))

theorem screen {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        [Nonempty A] {q : Letters A} {r k m n s : ℕ} {K : Channel (width r) A}
        (hc : Meet.Mixing.Interior K) {B : ℝ} {f : Word A k → ℝ}
        (g : (↥(box (combine s r) \ box (combine n r)) → A) → ℝ),
        k ≤ combine m r → m ≤ n → n ≤ s →
        (m+16 ≤ n → Tree.Visits ν q.toMeasure id (Meet.Terminal.rule hc) n δ) →
        0 ≤ B → (∀ w, |f w| ≤ B) →
        let μ := paired hc q
        let X := f ∘ word k (Prod.fst (β := Site → A))
        let V := box (combine s r) \ box (combine n r)
        let Y := fun z : (Site → A) × (Site → A) => g (V.restrict z.1)
        |(∫ z, X z * Y z ∂μ) - ∫ z, (μ[X | windowInfo A s]) z * Y z ∂μ| ≤
          C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B * Meet.Mixing.second q V g := by
  obtain ⟨δ,C,c,hδ,hC,hc,hp⟩ := extended_prediction hν Current.bounded_twist
  refine ⟨δ,2*C,c,hδ,by positivity,hc,?_⟩
  intro A _ _ _ _ q r k m n s K hc B f g hk hm hn hv hB hf μ X V Y
  have hu := (extended_measurable (H := A) (A := A) r n s s).comap_le
  have hj : windowInfo A s ≤ MeasurableSpace.comap (extended (A := A) (H := A) r n s s) inferInstance :=
    (comap_measurable (extended (H := A) (A := A) r n s s)).fst.comap_le
  have ht : Test f B := ⟨measurable_of_finite _,hf⟩
  have hx : Test X B := ht.comp (Tree.word_measurable k measurable_fst)
  have hX : MemLp X 2 μ :=
    MemLp.of_bound hx.1.aestronglyMeasurable B (.of_forall fun z => hx.2 z)
  have hy : Measurable[MeasurableSpace.comap (extended (A := A) (H := A) r n s s) inferInstance] Y := outer_measurable g
  obtain ⟨D,hD⟩ := (Set.finite_range (fun v => |g v|)).bddAbove
  have hY : MemLp Y 2 μ := MemLp.of_bound (hy.mono hu le_rfl).aestronglyMeasurable D
    (.of_forall fun z => hD (Set.mem_range_self (V.restrict z.1)))
  have hb := hp hk hm hn le_rfl hv ht
  have hsmall := (smaller (window_mono hn) hj hu hX).trans hb
  refine (Meet.Separation.residual hX hY hu hy (by positivity) (by positivity) hb hsmall).trans_eq ?_
  rw [show Real.sqrt (∫ z, Y z ^ 2 ∂μ) = _ from square hc q V g]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
