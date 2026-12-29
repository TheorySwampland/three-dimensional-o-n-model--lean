module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Triangle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Choice

/-! The price of a table is its prediction at a lattice wall, uniformly over
all lattices whose magnetic law converges to the given cluster law. It
controls the expectation and the reflected norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg prediction_smul
  prediction_add_le)
open Stress.Fixed.Shell (mirror mirror_sq mirror_nonneg mirror_bound_of_twist)
open Stress.Fixed.Construction (WallGate.heatedPinning)
open Equator.Rigid (axialUnit normalizedKernel)
open Collision (cell)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2}

/-- One sequence of lattices whose magnetic law converges to `Q`, with
radii which converge in physical units and sites for all points. -/
structure Mesh (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (ρ : ℝ) where
  spacing : ℕ → Spacing
  radius : ℕ → ℕ
  site : ℕ → Point 2 → Site
  vanishing : Vanishing spacing
  law : Tendsto (fun i => law ν F (probeUnit ν F p) (spacing i)) atTop (𝓝 Q)
  scale : Tendsto (fun i => (spacing i).val * (radius i : ℝ)) atTop (𝓝 ρ)
  tracks : Tracks spacing site Set.univ

variable {ρ M N : ℝ} {S T : Table}

theorem Mesh.exists (hQ : Q ∈ clusterLaws ν F p) (hρ : 0 ≤ ρ) : Nonempty (Mesh ν F p Q ρ) := by
  obtain ⟨a,ha,hl⟩ := hQ
  refine ⟨⟨a,fun i => ⌊ρ / (a i).val⌋₊,fun i => cell (a i),ha,hl,?_,tracks_cell ha _⟩⟩
  refine (tendsto_const_nhds (x := ρ)).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ha
  have hi := (a i).property
  have h₁ := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hρ hi.le)) hi.le
  have h₂ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (ρ / (a i).val)) hi
  rw [mul_div_cancel₀ ρ hi.ne'] at h₁ h₂
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [h₁,h₂,hi]

variable (hν : IsFreeBoundaryState betaChi ν)

def Mesh.read (m : Mesh ν F p Q ρ) (T : Table) (i : ℕ) : Observable :=
  sample (axialUnit hν (m.spacing i)).val (m.site i) T

/-- The price of a table at the wall of radius `ρ` around the origin,
on every lattice which realizes the law. -/
def Priced (F : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) (T : Table) (ρ M : ℝ) : Prop :=
  ∀ m : Mesh ν F p Q ρ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    prediction (m.read hν T i) (m.radius i) ≤ M + ε

variable {hν}

theorem Priced.mono (h : Priced hν F p Q T ρ M) (hM : M ≤ N) : Priced hν F p Q T ρ N :=
  fun m ε hε => (h m ε hε).mono fun _ hi => hi.trans (by gcongr)

theorem Priced.nonneg (h : Priced hν F p Q T ρ M) (hQ : Q ∈ clusterLaws ν F p) (hρ : 0 ≤ ρ) :
    0 ≤ M := by
  obtain ⟨m⟩ := Mesh.exists hQ hρ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨i,hi⟩ := (h m ε hε).exists
  exact (prediction_nonneg _ _).trans hi

theorem Priced.add (hS : Priced hν F p Q S ρ M) (hT : Priced hν F p Q T ρ N) :
    Priced hν F p Q (S+T) ρ (M+N) := by
  intro m ε hε
  filter_upwards [hS m (ε/2) (half_pos hε),hT m (ε/2) (half_pos hε)] with i h₁ h₂
  rw [Mesh.read,sample_add]
  refine (prediction_add_le (sample_bounded _ _ S) (sample_bounded _ _ T) _).trans ?_
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem Priced.smul (hT : Priced hν F p Q T ρ M) (c : ℝ) :
    Priced hν F p Q (c • T) ρ (|c| * M) := by
  intro m ε hε
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [hT m (ε/(|c|+1)) (div_pos hε hc)] with i h
  rw [Mesh.read,sample_smul,prediction_smul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg c)).trans ?_
  rw [mul_add]
  gcongr
  rw [mul_div_assoc',div_le_iff₀ hc]
  linarith only [mul_nonneg hε.le (zero_le_one' ℝ),mul_comm |c| ε,hε]

theorem Mesh.inside (m : Mesh ν F p Q ρ) (hT : T ∈ Clean (ball 0 ρ)) :
    ∀ᶠ i in atTop, DependsOn (m.read hν T i) (box (m.radius i) : Set Site) := by
  obtain ⟨V,hV,hT⟩ := clean_finite hT
  have h (x) (hx : x ∈ V) : ∀ᶠ i in atTop, m.site i x ∈ box (m.radius i) := by
    have hi := (m.tracks x (Set.mem_univ x)).norm
    have hl := hi.eventually_lt m.scale (mem_ball_zero_iff.mp (hV hx))
    filter_upwards [hl] with i hi
    apply mem_box_norm.mpr
    exact (mul_le_mul_iff_right₀ (m.spacing i).property).mp
      ((Current.Lattice.Layer.norm_position (m.spacing i) _).trans hi.le)
  filter_upwards [(Finset.eventually_all V).mpr h] with i hi
  exact sample_depends hT fun x hx => Finset.mem_coe.mpr (hi x hx)

theorem Mesh.positive (m : Mesh ν F p Q ρ) (hρ : 0 < ρ) : ∀ᶠ i in atTop, 0 < m.radius i := by
  filter_upwards [m.scale.eventually (lt_mem_nhds hρ)] with i hi
  by_contra h
  have h₀ : m.radius i = 0 := by omega
  rw [h₀,Nat.cast_zero,mul_zero] at hi
  exact hi.false

theorem Mesh.limit (m : Mesh ν F p Q ρ) (hS : IsRawField F) (hp : p ≠ 0) {U : Set (Point 2)}
    (hT : T ∈ Clean U) : Tendsto (fun i => ∫ σ, m.read hν T i σ ∂ν.toMeasure) atTop
      (𝓝 (value (normalizedKernel Q) T)) :=
  sample_limit hν hS hp m.vanishing m.law hT fun x _ => m.tracks x (Set.mem_univ x)

/-- The expectation and the reflected norm are bounded by the price. -/
theorem controlled (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → ∀ {T : Table} {ρ M : ℝ}, 0 < ρ → T ∈ Clean (ball 0 ρ) →
      Priced hν F p Q T ρ M → |value (normalizedKernel Q) T| ≤ C*M ∧
        ∀ s : ℝ, 8*ρ < s → value (normalizedKernel Q) (T * reflect s T) ≤ (C*M)^2 := by
  have ht := Current.bounded_twist
  obtain ⟨C,hC,hc⟩ := WallGate.heatedPinning ht
  obtain ⟨D,hD,hd⟩ := mirror_bound_of_twist hν ht
  refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
  intro F p Q hS hp hQ T ρ M hρ hT h
  have hM := h.nonneg hQ hρ.le
  obtain ⟨m⟩ := Mesh.exists hQ hρ.le
  have hb (i) : IsBoundedObservable (m.read hν T i) := sample_bounded _ _ T
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto (m.limit (hν := hν) hS hp hT).abs ?_
    filter_upwards [h m (ε/C) (div_pos hε hC),m.inside hT,m.positive hρ] with i hi hs hr
    refine (Thermal.Dose.Transport.mean_bound hν hr hC (hc betaChi Threshold.betaChi_pos.le le_rfl
      _ hr).1 (hb i) hs).trans ((mul_le_mul_of_nonneg_left hi hC.le).trans ?_)
    rw [mul_add,mul_div_cancel₀ ε hC.ne']
    gcongr
    exact le_max_left _ _
  · intro s hs
    have hs' : 0 ≤ s := (mul_nonneg (by norm_num) hρ.le).trans hs.le
    have hbelow : ∀ x ∈ ball (0 : Point 2) ρ, x 2 < s := fun x hx =>
      ((le_abs_self _).trans ((norm_le_pi_norm x 2).trans (mem_ball_zero_iff.mp hx).le)).trans_lt
        ((le_mul_of_one_le_left hρ.le (by norm_num)).trans_lt hs)
    have hd' : Disjoint (ball (0 : Point 2) ρ) (turn s '' ball 0 ρ) := by
      refine Set.disjoint_left.mpr fun x hx ⟨y,hy,he⟩ => ?_
      have h₁ := hbelow x hx
      have h₂ := hbelow y hy
      rw [← he,turn_height] at h₁
      linarith only [h₁,h₂]
    let k (i : ℕ) : ℕ := ⌊s / (m.spacing i).val⌋₊
    have hk : Tendsto (fun i => (m.spacing i).val * (k i : ℝ)) atTop (𝓝 s) := by
      refine (tendsto_const_nhds (x := s)).congr_dist ?_
      refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) m.vanishing
      have hi := (m.spacing i).property
      have h₁ := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hs' hi.le)) hi.le
      have h₂ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (s / (m.spacing i).val)) hi
      rw [mul_div_cancel₀ s hi.ne'] at h₁ h₂
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith only [h₁,h₂,hi]
    have hk' : Tendsto (fun i => (m.spacing i).val * ((2 * (k i : ℤ) : ℤ) : ℝ)) atTop (𝓝 (2*s)) :=
      (hk.const_mul 2).congr fun i => by push_cast; ring
    have hl := pair_limit hν hS hp m.vanishing m.law hT hT hd'
      (fun x _ => m.tracks x (Set.mem_univ x)) (fun x _ => m.tracks x (Set.mem_univ x)) hk'
    have hbig : ∀ᶠ i in atTop, 8 * m.radius i < k i := by
      filter_upwards [(m.scale.const_mul 8).eventually_lt hk hs] with i hi
      have hi' : (m.spacing i).val * (8 * (m.radius i : ℝ)) < (m.spacing i).val * k i := by
        linarith only [hi]
      exact_mod_cast (mul_lt_mul_iff_right₀ (m.spacing i).property).mp hi'
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hcont : Tendsto (fun ε : ℝ => (D*(M+ε))^2) (𝓝[>] 0) (𝓝 ((D*M)^2)) := by
      have hc : Continuous fun ε : ℝ => (D*(M+ε))^2 := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa only [add_zero] using this
    obtain ⟨ε,hε,hε'⟩ := ((hcont.eventually_lt_const
      (show (D*M)^2 < (D*M)^2 + δ by linarith only [hδ])).and self_mem_nhdsWithin).exists
    refine lt_of_le_of_lt (b := (D*(M+ε))^2) ?_ (hε.trans_le ?_)
    · refine le_of_tendsto hl ?_
      filter_upwards [h m ε hε',m.inside hT,m.positive hρ,hbig] with i hi hin hr hk
      have hx := (hb i)
      have hx' : MemLp (m.read hν T i) 2 ν.toMeasure := by
        obtain ⟨B,hB⟩ := hx.2
        exact .of_bound hx.1.aestronglyMeasurable B (.of_forall hB)
      have he := mirror_sq hν hx.1 hx' hin (show m.radius i ≤ k i by omega)
      refine he.symm.le.trans (pow_le_pow_left₀ (mirror_nonneg _ _ _) ?_ 2)
      exact (hd _ hr _ hx.1 hx' hin _ hk).trans (mul_le_mul_of_nonneg_left hi hD.le)
    · gcongr
      exact le_max_right _ _

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
