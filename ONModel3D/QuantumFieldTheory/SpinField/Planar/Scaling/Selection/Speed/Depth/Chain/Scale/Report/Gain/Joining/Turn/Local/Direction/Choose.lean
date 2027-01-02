module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Direction.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Uniform

/-! Construct the stopped panels at once so that the cost, analytic disk, and operator all agree across directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction

open Filter Acceleration Network Network.Flow
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Menu (Column Signal)
open Acceleration.Bundle (Activity Sheet)
open Lag (Collar)
open scoped Classical Topology NNReal ENNReal

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    (X₀ : Supply κ Q Δ p d u η)
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : V → B) (curve : B → Table.Map X₀.F.Tone)
    (o : V → Operations X₀.F r H δ η θ C)

local notation "F₀" => Sheet Site (low Q Δ p)
local notation "E₀" => Activity X₀.F u r
local notation "I₀" => Unit × Option (Finset Site)
local notation "path" => fun (v : V) (t : ℝ) => curve (t • e v)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

local notation "start" => fun k : V × I₀ =>
  localSeed X₀ z g (Euclidean.constant (o (Prod.fst k))) (Acceleration.Cluster.Budget.one hp) (Prod.snd k)
local notation "next₀" => fun v : V => Draw.advance X₀ g hp (path v)
local notation "Y₀" => fun v : V =>
  Panel X₀ z g (Euclidean.constant (o v)) hp (path v) M P D

variable (w : Collar X₀.F u r (r*δ/10) a) (hd : BlockDepth X₀ w M m n C P D)
    (hr : Ready X₀ z w n P D)
    (he : ∀ v, ‖e v‖ ≤ 1) (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)

include hd hr he h₀ ha in
set_option maxHeartbeats 2400000 in
theorem choose {K : ℝ} (v₀ : V) (hK : ∀ v, (o v).bound = K) :
    ∃ Y : ∀ v, Y₀ v, ∃ L s r : ℝ,
      (∀ v, (Y v).cost = L ∧ (Y v).disk = s ∧ (Y v).ball = r) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, (Y v).branch.Reads t := by
  let _ : CompleteSpace (low Q Δ p) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨d₀,hb,hs,hj,ha₀,hq,hi,hm,hv⟩ := hr
  have hl := Draw.real X₀ g hp (path v₀) (by simp [h₀]) (analytic X₀ e curve ha v₀)
    w (seed X₀ z g (o v₀) hp.one).series (Euclidean.first X₀ z g (o v₀) hp.one)
  obtain ⟨R,hR,hg⟩ := Scalar.enlarge hl hb hd.one hd.budget.pos ha₀
  obtain ⟨cu⟩ := seed_cover X₀ z g hp o v₀ hK
  obtain ⟨cv⟩ := advance_cover X₀ g hp e curve he h₀ ha
  have hj' (k : V × I₀) (x : F₀) :
      fderiv ℝ (Function.uncurry (start k)) 0 (0,x) = (d₀.adjoin (fun _ => R)).J x := by
    rw [local_derivative X₀ z g _ hp.one (Scalar.Direction.slice cu k.1)]
    change (Bundle.repeatAlong id z.Y.J x,0) = (d₀.J x,0)
    rw [hj]
  have hg' (v : V) (j : ℕ) (x : E₀) :
      fderiv ℝ (Function.uncurry (next₀ v)) 0 (0,x) = (d₀.adjoin (fun _ => R)).A j x :=
    (same X₀ g hp e curve h₀ ha v v₀ x).trans (hg j x)
  obtain ⟨c,s',r',f,hf⟩ := Scalar.Direction.uniform (step := next₀) cu cv hd.budget hR hj' hg'
    (fun k => local_base X₀ z g (Euclidean.constant (o (Prod.fst k))) (Acceleration.Cluster.Budget.one hp) (Prod.snd k))
    (.of_forall fun t v => Multi.substitute_zero _ _ t)
  exact ⟨fun v => ⟨c,s',r',d₀,hs,w,hq,hi,ha₀,hj,R,hm.adjoin Bundle.homogeneous_enlarge _,
    fun sp => (hv sp).adjoin (Turn.extend _ _ _ _ _) _,f v⟩,
    c,s',r',fun v => ⟨rfl,rfl,rfl⟩,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction
end
