module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History.Repeated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sensor

/-! Block translations intertwine the actual posterior operators
between successive letter laws. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open StatisticalMechanics MeasureTheory Reference Filter Finset
open Meet.Reading Meet.Reading.Orbit
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Function

section Posterior

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p q : Letters A} {m : ℕ} {K : Channel (width m) A}

private theorem integral_column (hpos : ∀ V x, 0 < entries q V x) (hk : K.push q = p)
    (S : Finset Site) (v : ↥S → A) (f : Hilbert q) :
    (∫ y in event S v, Reverse.posterior (Hilbert.sample q hpos) hk f y ∂p.toMeasure) =
      ∫ x, f x * (K.block S ((K.support S).restrict x)).mass v ∂q.toMeasure := by
  let V := K.support S
  let c (w : ↥V → A) := (K.block S w).mass v
  let F (w : ↥V → A) := (event V w).indicator (fun x => f x * c w)
  have hf := (Lp.memLp f).integrable (by norm_num)
  rw [Spatial.column hpos hk (show K.support S ⊆ V from le_rfl)]
  calc
    _ = ∑ w : ↥V → A, ∫ x, F w x ∂q.toMeasure := by
      refine sum_congr rfl fun w _ => ?_
      unfold F
      rw [integral_indicator (measurable_event V w), integral_mul_const]
      rfl
    _ = ∫ x, ∑ w : ↥V → A, F w x ∂q.toMeasure :=
      (integral_finsetSum _ fun w _ => (hf.mul_const (c w)).indicator (measurable_event V w)).symm
    _ = _ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [F, Set.indicator_apply, event, mem_cylinder, Set.mem_singleton_iff,
        sum_ite_eq, mem_univ, ite_true, c, V]

theorem translate_step (hp : Homogeneous p) (hq : Homogeneous q)
    (hpos : ∀ V x, 0 < entries q V x) (hk : K.push q = p) (u : Site) (f : Hilbert q) :
    Reverse.posterior (Hilbert.sample q hpos) hk (Meet.Restart.Layer.translate hq (width m • u) f) =
      Meet.Restart.Layer.translate hp u (Reverse.posterior (Hilbert.sample q hpos) hk f) := by
  let P := Reverse.posterior (Hilbert.sample q hpos) hk (Meet.Restart.Layer.translate hq (width m • u) f)
  let Q := Meet.Restart.Layer.translate hp u (Reverse.posterior (Hilbert.sample q hpos) hk f)
  have hP := (Lp.memLp P).integrable (by norm_num)
  have hQ := (Lp.memLp Q).integrable (by norm_num)
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _ hP hQ fun S hs _ => ?_)
  refine Tree.alignment measurable_id measurable_id hP hQ (.of_forall fun N v => ?_) S hs
  change (∫ x in event (box N) v, P x ∂p.toMeasure) = ∫ x in event (box N) v, Q x ∂p.toMeasure
  unfold P Q
  rw [Meet.Restart.Layer.event_translate hp, integral_column hpos hk, integral_column hpos hk]
  let V := StatisticalMechanics.move (-u) (box N)
  let w := v ∘ (moveIndex (-u) (box N)).symm
  let F (x : Site → A) := f x * (K.block V ((K.support V).restrict x)).mass w
  have hF : AEStronglyMeasurable F q.toMeasure :=
    (Lp.memLp f).aestronglyMeasurable.mul
      (((measurable_of_finite (fun x => (K.block V x).mass w)).comp
        (Finset.measurable_restrict (X := fun _ : Site => A) (K.support V))).aestronglyMeasurable)
  have hv := Meet.Restart.Layer.shift_preserves hq (width m • u)
  refine (integral_congr_ae (g := F ∘ Reference.shift (width m • u)) ?_).trans ?_
  · filter_upwards [Meet.Restart.Layer.translate_ae hq (width m • u) f] with x hx
    have hz : Reference.shift (width m • (-u)) (Reference.shift (width m • u) x) = x := by
      funext i
      rw [Reference.shift, Reference.shift, smul_neg, add_neg_cancel_left]
    have he := Meet.Restart.Layer.columns_shift K (-u) (box N) v (Reference.shift (width m • u) x)
    rw [hz] at he
    exact congrArg₂ (· * ·) hx he.symm
  have hF' : AEStronglyMeasurable F (q.toMeasure.map (Reference.shift (width m • u))) :=
    hv.map_eq.symm ▸ hF
  exact ((integral_map hv.measurable.aemeasurable hF').symm).trans (by rw [hv.map_eq])

end Posterior

open Critical NonGaussian Stress
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart Meet.Restart
open UniqueCFT.Report (Law)

theorem homogeneous {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (L n : ℕ) :
    Homogeneous (letters hν S h ψ freq g m z t L n) := by
  rw [← Clump.actual_draw hν hS h hψ freq g z t L n]
  let l := radius m L n
  let P := masked hν hS h hψ (accepted ν g m z t L) freq g m z t L n
  have hr : Repeated l P.read := masked_repeated hν hS h hψ _ freq g m z t L n
  let τ (i : Site) := StatisticalMechanics.shift (N := 2) (Block.center 0 l i)
  refine (Clump.reading P).homogeneous ν τ
    (fun i => (Threshold.state_of_free hν).stationary (Block.center 0 l i)) ?_
  intro i σ j
  change P.read σ (i + j) = P.read (τ i σ) j
  rw [hr σ (i + j), hr (τ i σ) j]
  unfold τ
  rw [Stiffness.Stem.shift_shift]
  simp only [Block.center, zero_add, smul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
