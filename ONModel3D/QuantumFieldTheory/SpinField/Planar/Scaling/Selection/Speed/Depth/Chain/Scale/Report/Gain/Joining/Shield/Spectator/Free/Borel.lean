module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Continuous

/-! Recover Borel dependence on the physical lattice for every valid drawing, by two pointwise limits of finite continuous spin evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

theorem eval_exact (T : Table) {f : ℕ → Fin 2 × Point 2 → ℝ} {g : Fin 2 × Point 2 → ℝ}
    (h : ∀ v, ∀ᶠ n in atTop, f n v = g v) :
    ∀ᶠ n in atTop, MvPolynomial.eval (f n) T = MvPolynomial.eval g T := by
  induction T using MvPolynomial.induction_on with
  | C a => exact .of_forall fun n => by rw [MvPolynomial.eval_C,MvPolynomial.eval_C]
  | add T U ht hu =>
    filter_upwards [ht,hu] with n hn hm
    rw [map_add,map_add,hn,hm]
  | mul_X T v ht =>
    filter_upwards [ht,h v] with n hn hm
    rw [map_mul,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X,hn,hm]

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 160000 in
theorem sample_borel (h : Table.Sound (normalizedKernel Q) Δ k A B)
    (a : Spacing) (z : ℝ) :
    Measurable fun y : Drawing A B s × Ω =>
      Table.sample z (Collision.cell a) (reading Q Δ k B y.1.val) y.2 := by
  have hm (I : Finset Site) : Measurable fun y : Drawing A B s × Ω =>
      MvPolynomial.eval (partialSpin a z I y.2) (reading Q Δ k B y.1.val) := by
    refine measurable_of_tendsto_metrizable (fun n =>
      (continuous_eval (s := s) h (smoothSpin a z I n) (smooth_continuous a z I n)).measurable)
      (tendsto_pi_nhds.mpr fun y => ?_)
    exact tendsto_const_nhds.congr' ((eval_exact (reading Q Δ k B y.1.val)
      (f := fun n => smoothSpin a z I n y.2) (smooth_exact a z I y.2)).mono fun n hn => hn.symm)
  refine measurable_of_tendsto_metrizable (fun n => hm (box n)) (tendsto_pi_nhds.mpr fun y => ?_)
  exact tendsto_const_nhds.congr' ((eval_exact (reading Q Δ k B y.1.val)
    (f := fun n => partialSpin a z (box n) y.2) (partial_exact a z y.2)).mono fun n hn => hn.symm)

theorem response_borel (h : Table.Sound (normalizedKernel Q) Δ k A B)
    (a : Spacing) (z : ℝ) {Y : Ω → ℝ} (hy : Measurable Y)
    (ν : Collision.State) :
    Measurable fun y : Drawing A B s =>
      ∫ σ, Table.sample z (Collision.cell a) (reading Q Δ k B y.val) σ * Y σ ∂ν.toMeasure :=
  ((sample_borel h a z).mul (hy.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem clear_borel (A B : ℝ) (O : Set (Point 2)) :
    MeasurableSet {x : Drawing A B s | Clear B x.val O} := by
  refine IsClosed.measurableSet ?_
  simp only [Clear,Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le ?_ ?_
  · exact continuous_const.mul ((Table.continuous_extent B i).comp continuous_subtypeVal)
  exact continuous_const.dist ((Table.continuous_center (Diagram.first i)).comp continuous_subtypeVal)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
