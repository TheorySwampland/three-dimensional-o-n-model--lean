module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Unfold
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Balance

@[expose] public section
noncomputable section

set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 1024

/-! Integer layers with an exponential margin can be summed in
operator norm after undoing the phase discount. The input may
encode a whole measurable family of scalar diagrams. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open Chart.Phase (along geometric multiplier folded)
open scoped Topology Ring

variable {H V U G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {θ : ℝ}
    {Y : ℤ → H →L[ℝ] G →L[ℝ] V}

def weighted_layer (θ : ℝ) (Y : ℤ → H →L[ℝ] G →L[ℝ] V) (n : ℤ) :
    H →L[ℝ] Corrections G →L[ℝ] G →L[ℝ] V :=
  ((ContinuousLinearMap.compL ℝ (Corrections G) (G →L[ℝ] G) (G →L[ℝ] V)).flip
    (recover θ n)).comp ((ContinuousLinearMap.compL ℝ G G V).comp (Y n))

theorem layer_test (hθ : 0 < θ) (Y : ℤ → H →L[ℝ] G →L[ℝ] V)
    (n : ℤ) (x : H) (q : Corrections G) :
    ‖weighted_layer θ Y n x q‖ ≤ ‖Y n‖ * (θ ^ n.natAbs)⁻¹ * ‖x‖ * ‖q‖ := by
  change ‖(Y n x).comp (recover θ n q)‖ ≤ _
  refine ((Y n x).opNorm_comp_le _).trans ?_
  refine (mul_le_mul ((Y n).le_opNorm x) (recover_norm hθ n q) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

def PaidLayers (θ : ℝ) (Y : ℤ → H →L[ℝ] G →L[ℝ] V) : Prop :=
  Summable (fun n : ℤ => ‖Y n‖ * (θ ^ n.natAbs)⁻¹)

theorem layers_of_decay {τ C : ℝ} (ht : 0 ≤ τ) (htθ : τ < θ)
    (hy : ∀ n, ‖Y n‖ ≤ C * τ ^ n.natAbs) : PaidLayers θ Y := by
  have hθ := ht.trans_lt htθ
  have hs : Summable (fun n : ℤ => C * (τ/θ)^n.natAbs) := by
    have hf := (summable_geometric_of_lt_one (div_nonneg ht hθ.le)
      ((div_lt_one hθ).mpr htθ)).mul_left C
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using hf
  unfold PaidLayers
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  rw [div_pow,div_eq_mul_inv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hy n) (by positivity)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! One continuous operator reconstructs all integer rows of the
insertion. Evaluation commutes with this absolutely converging sum. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open Chart.Phase (along geometric multiplier folded)
open scoped Topology Ring

variable {H V U G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {θ : ℝ}
    {Y : ℤ → H →L[ℝ] G →L[ℝ] V}

variable {Q U' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup U'] [NormedSpace ℝ U']

def assemble_layers (Z : ℤ → H →L[ℝ] Q →L[ℝ] U') : H →L[ℝ] Q →L[ℝ] U' :=
  ∑' n, Z n

theorem assemble_apply [CompleteSpace U'] (Z : ℤ → H →L[ℝ] Q →L[ℝ] U')
    {u : ℤ → ℝ} (hu : Summable u) (hn : ∀ n, 0 ≤ u n)
    (hb : ∀ n x q, ‖Z n x q‖ ≤ u n * ‖x‖ * ‖q‖) (x : H) (q : Q) :
    HasSum (fun n => Z n x q) (assemble_layers Z x q) := by
  have hs := Summable.of_norm_bounded (f := Z) hu
    (fun n => ContinuousLinearMap.opNorm_le_bound₂ (Z n) (hn n) (hb n))
  exact (ContinuousLinearMap.apply ℝ U' q).hasSum
    ((ContinuousLinearMap.apply ℝ (Q →L[ℝ] U') x).hasSum hs.hasSum)

theorem compose_layer {Z : V → H} {o : V} (hZ : AnalyticAt ℝ Z o)
    (W : H →L[ℝ] U') : AnalyticAt ℝ (fun v => W (Z v)) o :=
  (W.analyticAt _).comp hZ

def collect (θ : ℝ) (Y : ℤ → H →L[ℝ] G →L[ℝ] V) :
    H →L[ℝ] Corrections G →L[ℝ] G →L[ℝ] V :=
  assemble_layers (Q := Corrections G) (U' := G →L[ℝ] V) (weighted_layer θ Y)

variable [CompleteSpace V]

theorem PaidLayers.collect_apply (hy : PaidLayers θ Y) (hθ : 0 < θ) (x : H) (q : Corrections G) :
    HasSum (fun n => (Y n x).comp (recover θ n q)) (collect θ Y x q) :=
  assemble_apply (Q := Corrections G) (U' := G →L[ℝ] V)
    (weighted_layer θ Y) (u := fun n => ‖Y n‖ * (θ ^ n.natAbs)⁻¹) hy
    (fun n => by positivity) (layer_test hθ Y) x q

theorem PaidLayers.measured (hy : PaidLayers θ Y) (hθ : 0 < θ) (x : H)
    (L : V →L[ℝ] U) (e : U →L[ℝ] ℝ) (q : Corrections G) :
    HasSum (fun n => (e.comp (L.comp (Y n x))).comp (recover θ n q))
      (e.comp (L.comp (collect θ Y x q))) :=
  (ContinuousLinearMap.compL ℝ G V ℝ (e.comp L)).hasSum (hy.collect_apply hθ x q)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Restore the integer power of the measured period after the
undisplaced row and its geometric correction have been summed. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open Chart.Phase (along geometric multiplier folded)
open scoped Topology Ring

variable {H V U G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {θ : ℝ}
    {Y : ℤ → H →L[ℝ] G →L[ℝ] V}

variable {M : G →L[ℝ] G} {A : G →L[ℝ] U}

def total_field (θ : ℝ) (L : V →L[ℝ] U) (Y : ℤ → H →L[ℝ] G →L[ℝ] V)
    (x : H) (M : G →L[ℝ] G) (A : G →L[ℝ] U) : G →L[ℝ] U :=
  A + (L.comp (collect θ Y x (charges θ (1+M)))).comp M

theorem fold_charge (h : IsUnit (1+M)) (n : ℤ) (a : G →L[ℝ] ℝ)
    (hp : recover θ n (charges θ (1+M)) = geometric (1+M) n) :
    folded a M n = a + (a.comp (recover θ n (charges θ (1+M)))).comp M := by
  rw [folded,Chart.Phase.along_eq h,add_sub_cancel_left,hp]
  ext z
  change a (z + geometric (1+M) n (M z)) = a z + a (geometric (1+M) n (M z))
  exact map_add a _ _

variable [CompleteSpace V]

theorem PaidLayers.period_sum (hy : PaidLayers θ Y) (hθ : 0 < θ) (x : H)
    (L : V →L[ℝ] U) (e : U →L[ℝ] ℝ)
    (h : IsUnit (1+M)) (hp : ∀ n, recover θ n (charges θ (1+M)) = geometric (1+M) n)
    (ha : HasSum (fun n => e.comp (L.comp (Y n x))) (e.comp A)) :
    HasSum (fun n => folded (e.comp (L.comp (Y n x))) M n)
      (e.comp (total_field θ L Y x M A)) := by
  have hc := ((ContinuousLinearMap.compL ℝ G G ℝ).flip M).hasSum
    (hy.measured hθ x L e (charges θ (1+M)))
  have he : e.comp (total_field θ L Y x M A) =
      e.comp A + (e.comp (L.comp (collect θ Y x (charges θ (1+M))))).comp M := by
    ext y
    exact map_add e _ _
  rw [he]
  exact (ha.add hc).congr_fun fun n => fold_charge h n _ (hp n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! The full derivative field and the table adjustment share one
measurable analytic family. It suffices to check the sum without
the period powers against each scalar test. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open Chart.Phase (along geometric multiplier folded)
open scoped Topology Ring

variable {H V U G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {θ : ℝ}
    {Y : ℤ → H →L[ℝ] G →L[ℝ] V}

variable [CompleteSpace V] [CompleteSpace G]
    {o : V} {L : V →L[ℝ] U} {B : V → G →L[ℝ] G}
    {A : V → G →L[ℝ] U} {Z : V → H}
    {Ω : Type*} {test : Ω → U →L[ℝ] ℝ}

theorem PaidLayers.rows (hy : PaidLayers θ Y) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (ht : ∀ u v : U, (∀ i, test i u = test i v) → u = v)
    (hZ : AnalyticAt ℝ Z o)
    (hB : AnalyticAt ℝ B o) (h₀ : B o = 0)
    (ha : ∀ᶠ v in 𝓝 o, ∀ i,
      HasSum (fun n => (test i).comp (L.comp (Y n (Z v)))) ((test i).comp (A v))) :
    PeriodRows θ o L test B A (fun v => total_field θ L Y (Z v) (B v) (A v))
      (fun v => collect θ Y (Z v)) := by
  refine ⟨hθ,ht,compose_layer (U' := Corrections G →L[ℝ] G →L[ℝ] V) hZ (collect θ Y),?_⟩
  have hb : Tendsto B (𝓝 o) (𝓝 0) := h₀ ▸ hB.continuousAt.tendsto
  filter_upwards [ha,hb.eventually (recover_near G hθ)] with v hv hr i
  exact ⟨_,hv i,hy.period_sum hθ.1 (Z v) L (test i) hr.1 hr.2 (hv i),
    hy.measured hθ.1 (Z v) L (test i)⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
