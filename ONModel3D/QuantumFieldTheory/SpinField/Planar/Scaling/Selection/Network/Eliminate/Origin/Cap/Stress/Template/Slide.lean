module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Branch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Prices of shifted tables. A table in a small ball may be moved inside
the unit ball at a fixed cost, so its shifts have a common price and a
common norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow flow_one)
open Equator.Rigid (Measured normalizedKernel)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem slide_place (i : Fin 3) (t : ℝ) : slide i t = place (t • axis i) := rfl

theorem clean_slide {W : Table} {κ r r' : ℝ} {i : Fin 3} {V : Set (Point 2)} (hW : W ∈ Clean V)
    (hV : Free κ r i V) (hr : r ≤ r') {t : ℝ} (ht : t ∈ Set.Icc 0 κ) : slide i t W ∈ Clean (Inner 0 r') := by
  refine clean_mono ?_ (clean_place (t • axis i) hW)
  rintro _ ⟨x,hx,rfl⟩
  exact inner_mono hr (hV x hx t ht)

/-- A finite table in a small ball admits small shifts. -/
theorem exists_free {W : Table} {r : ℝ} (hW : W ∈ Clean (Inner 0 r)) :
    ∃ V : Set (Point 2), W ∈ Clean V ∧ V ⊆ Inner 0 r ∧ ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ i, Free κ r i V := by
  obtain ⟨V,hV,hW'⟩ := clean_finite hW
  refine ⟨V,hW',hV,?_⟩
  have hopen : IsOpen (Inner (0 : Point 2) r) :=
    isOpen_compl_singleton.inter (isOpen_lt (Stress.Geometry.continuous_radius.comp (continuous_id.sub continuous_const))
      continuous_const)
  have h (i : Fin 3) (x : Point 2) (hx : x ∈ V) : ∀ᶠ t : ℝ in 𝓝 0, x + t • axis i ∈ Inner (0 : Point 2) r := by
    have hc : Continuous fun t : ℝ => x + t • (axis i : Point 2) := by fun_prop
    refine hc.continuousAt.eventually (hopen.eventually_mem ?_)
    simpa using hV hx
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin 3, ∀ x ∈ V, x + t • axis i ∈ Inner (0 : Point 2) r :=
    eventually_all.mpr fun i => (Filter.eventually_all_finset V).mpr fun x hx => h i x hx
  obtain ⟨ε,hε,h₂⟩ := Metric.eventually_nhds_iff.mp h₁
  filter_upwards [Ioo_mem_nhdsGT hε] with κ hκ i x hx t ht
  refine h₂ ?_ i x hx
  rw [dist_zero_right,Real.norm_of_nonneg ht.1]
  exact ht.2.trans_lt hκ.2

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Common price of all small shifts. -/
theorem slide_moved (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, Q ∈ clusterLaws ν F p →
      ∀ {W : Table} {M : ℝ}, W ∈ Clean (Ball 0 (unit/64)) → Moved hν F p Q Δ W 0 (unit/64) M →
        ∀ (i : Fin 3) (t : ℝ), 0 ≤ t → t ≤ unit/4 → Moved hν F p Q Δ (slide i t W) 0 unit (C*M) := by
  obtain ⟨C,hC,hc⟩ := branch hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hQ W M hW hM i t ht ht'
  have hu := unit_pos
  have hnorm : radius (t • axis i : Point 2) = t := by
    have h₁ : radius (axis i : Point 2) = 1 := by simp [radius,axis,Pi.single_apply]
    rw [Stress.Geometry.radius_smul ht,h₁,mul_one]
  have hz : Table.zoom Δ (t • axis i) 1 W = slide i t W := by
    refine push_congr hW (fun x _ => ?_) fun x _ => Real.one_rpow _
    rw [one_smul,add_comm]
  have hmove := hM.zoom (v := t • axis i) one_pos hW
  rw [hz,smul_zero,add_zero,one_mul] at hmove
  have hin : slide i t W ∈ Clean (Ball (t • axis i) (unit/64)) := by
    refine clean_mono ?_ (clean_place (t • axis i) hW)
    rintro _ ⟨x,hx,rfl⟩
    change radius (x + t • axis i - t • axis i) < _
    rw [add_sub_cancel_right]
    have := (show radius (x - 0) < unit/64 from hx)
    rwa [sub_zero] at this
  have h := hc (Δ := Δ) hQ (n := 1) (fun _ => t • axis i) (fun _ => unit/64) (fun _ => M) (fun _ => slide i t W)
    (c := 0) (r := unit) hu (fun _ => by positivity) (fun _ => hin)
    (fun a b hab => absurd (Subsingleton.elim a b) hab) (fun _ => by rw [sub_zero,hnorm]; exact ht')
    (fun _ => by linarith only) (fun _ => hmove)
  simpa using h

/-- The radial norm of a table is bounded by its price. -/
theorem state_price (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → System Q Δ → ∀ {W : Table} {M : ℝ}, 0 ≤ M → W ∈ Clean (Inner 0 unit) →
        Moved hν F p Q Δ W 0 unit M → ‖Table.state (normalizedKernel Q) Δ W‖ ≤ C*M := by
  obtain ⟨C,hC,hc⟩ := sphere_bound hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hS hp hQ s W M hM hW hm
  have h := hc hS hp hQ s.geometry.conformal unit_pos (by unfold unit; norm_num) one_pos hW hm
  rw [sphere_state s.geometry.conformal s.geometry.bounded one_pos le_rfl
    (clean_mono (inner_mono (by unfold unit; norm_num)) hW),inv_one,
    flow_one s.geometry.conformal s.geometry.bounded] at h
  exact le_of_sq_le_sq h (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
