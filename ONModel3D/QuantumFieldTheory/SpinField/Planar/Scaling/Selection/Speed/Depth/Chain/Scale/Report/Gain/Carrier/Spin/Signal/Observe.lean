module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Result
import Mathlib.Tactic.Positivity

/-! Read the low energy coordinates of a summable family of
letter tests. A vanishing family of probes kills all the readings
of its sum by the one-site gradient criterion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Critical NonGaussian
open Selection.Meet.Reading (Hilbert)
open Selection.Meet.Restart
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {m : ℕ} {Δ d : ℝ} {v : Model Q Δ m A} {z : space Q Δ}
    {o : Observation v d z} {V W : Hilbert v.q} {x y : ℝ}

def Observes (o : Observation v d z) (V : Hilbert v.q) (x : ℝ) : Prop :=
  ∃ X : regular v.fixed, X.val = V ∧ o.read X = x

theorem Observes.sub (hv : Observes o V x) (hw : Observes o W y) :
    Observes o (V-W) (x-y) := by
  obtain ⟨X,rfl,rfl⟩ := hv
  obtain ⟨Y,rfl,rfl⟩ := hw
  exact ⟨X-Y,rfl,map_sub _ _ _⟩

theorem Observes.smul (hv : Observes o V x) (a : ℝ) : Observes o (a • V) (a*x) := by
  obtain ⟨X,rfl,rfl⟩ := hv
  exact ⟨a • X,rfl,map_smul o.read _ _⟩

theorem Observes.sum {I : Type} {V : I → Hilbert v.q} {x : I → ℝ}
    (hv : ∀ i, Observes o (V i) (x i)) (S : Finset I) :
    Observes o (∑ i ∈ S, V i) (∑ i ∈ S, x i) := by
  unfold Observes at hv
  choose X hX hread using hv
  refine ⟨∑ i ∈ S, X i,?_,?_⟩
  · simp only [Submodule.coe_sum,hX]
  · simp only [map_sum,hread]

local notation "P" => Carrier.advance v.homogeneous (model_positive v) v.fixed

theorem Observes.step (hv : Observes o V x) (hz : Lowest z) :
    Observes o (P V) (Observation.factor m d * x) := by
  obtain ⟨X,rfl,rfl⟩ := hv
  exact ⟨Layer.advance v.homogeneous v.estimates X,
    (stationary_step v.homogeneous (model_positive v) v.estimates X).symm,o.collect hz X⟩

theorem Observes.series {V : ℕ → Hilbert v.q} {x : ℕ → ℝ}
    (hv : ∀ n, Observes o (V n) (x n)) (hs : SeriesBounds (model_positive v) V)
    (X : regular v.fixed) (he : X.val = ∑' n, V n) :
    Tendsto (fun N => ∑ n ∈ range N, x n) atTop (𝓝 (o.read X)) := by
  obtain ⟨a,ha,D,hD,hf⟩ := hs 1 one_pos
  obtain ⟨C,hC,hp⟩ := price_budget ha 3
  have ht := ((tendsto_sum_nat_add D).const_mul C).const_mul o.cost
  rw [mul_zero,mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
  obtain ⟨Y,hY,hY'⟩ := Observes.sum hv (range n)
  rw [norm_sub_rev,← hY',← map_sub]
  have h₁ := tail_decays (model_positive v) le_rfl ha hD hf n
  rw [← he,← hY,← Submodule.coe_sub] at h₁
  refine (o.read_bound _).trans (mul_le_mul_of_nonneg_left ?_ o.cost_nonneg)
  simpa only [Meet.Reading.Orbit.Moment.size,Meet.Reading.Orbit.Moment.price,Nat.cast_ofNat,
    ← toReal_eLpNorm,← Lp.norm_def] using! hp v (x := X-Y) h₁

variable {I : Type} [Fintype I] {κ : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem silent (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) (hd : d ≤ 3)
    (hz : z ∈ fixedEigen v.system v.orthogonal d) (o : Observation v d z)
    (hκ : 0 < κ) (hq : Lower v.q κ)
    {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v.q} (hL : ColumnBounds (model_positive v) L)
    (hu : ∀ n x, L n x ∈ symmetricSubspace v)
    (w : ℕ → (I → ℝ)) (hw : ∃ B : ℝ, ∀ n, ‖w n‖ ≤ B)
    (hzero : ∀ j, (∑' n, panel (model_positive v) v.homogeneous L j n (w n)) = 0)
    {x : ℕ → ℝ} (ho : ∀ n, Observes o (L n (w n)) (x n)) :
    Tendsto (fun N => ∑ n ∈ range N, x n) atTop (𝓝 0) := by
  have hs := hL.series w hw
  obtain ⟨X,hX,hX'⟩ := series_symmetric v hs (fun n => hu n _)
  change X.val = _ at hX'
  have hprobe (j) : Probe.read v.homogeneous j (canon (model_positive v) X.val) = 0 := by
    rw [hX',← probe_series hκ hq v.homogeneous j hL w hw]
    exact hzero j
  obtain ⟨a,ha,D,hD,hf⟩ := hs 1 one_pos
  have ht := series_decays (model_positive v) le_rfl ha hD hf
  rw [← hX'] at ht
  have hg := model_gradient v (x := X) ha ht (Probe.zero hκ hq v.homogeneous ha ht hprobe)
  rw [← Selection.Letter.Packet.Low.reading_zero hν hS hp hQ he hd hz o hX hg]
  exact Observes.series ho hs X hX'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
