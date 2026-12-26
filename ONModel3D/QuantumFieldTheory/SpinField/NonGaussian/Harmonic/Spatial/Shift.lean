module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Gap

/-! Physical motion of a whole group below a cut, on the original lattice representatives. The upper group stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

variable {p : Projection} {P : ι → Prop} [DecidablePred P]
  {u : ℝ} {m : α → ℕ} {d : α → ℤ}

structure Sequence (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ)
    (f : Filter α) (v : α → ℕ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  grows : Tendsto v f atTop
  selected : ∀ᶠ a in f, Selected ν η (v a)
  regular : ∃ C : ℝ, 0 < C ∧ Scale.Along ν η C f v

def move (p : Projection) (P : ι → Prop) [DecidablePred P] (d : α → ℤ) (x : α → ι → Site) :=
  fun a => Word.splitSites p.n P (d a) (x a)

def displaced (p : Projection) (P : ι → Prop) [DecidablePred P] (t : ℝ)
    (X : ι → Point 2) :=
  fun i : ι => if P i then X i else t • latticePoint 1 p.n.v + X i

theorem tends_step (n : Normal) (hd : Tendsto (fun a => (d a:ℝ) / 2^(v a)) f (𝓝 t)) :
    Tendsto (fun a => point (v a) (d a • n.v)) f (𝓝 (t • latticePoint 1 n.v)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  change Tendsto (fun a => point (v a) (d a • n.v) j) f (𝓝 (t * (1 * (n.v j:ℝ))))
  rw [one_mul]
  refine (hd.mul_const (n.v j:ℝ)).congr' (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [point_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Int.cast_mul,mul_div_right_comm]

theorem Lift.move (hx : Lift f v x X) (p : Projection) (P : ι → Prop) [DecidablePred P]
    (hd : Tendsto (fun a => (d a:ℝ) / 2^(v a)) f (𝓝 t)) :
    Lift f v (Spatial.move p P d x) (displaced p P t X) := by
  intro i
  by_cases he : P i
  · simpa only [Spatial.move,Word.splitSites,displaced,ite_eq_left he] using hx i
  simpa only [Spatial.move,Word.splitSites,displaced,ite_eq_right he,point_add] using
    (tends_step p.n hd).add (hx i)

theorem Lift.still (hx : Lift f v x X) (p : Projection) (P : ι → Prop) [DecidablePred P]
    (hd : Tendsto (fun a => (d a:ℝ) / 2^(v a)) f (𝓝 0)) :
    Lift f v (Spatial.move p P d x) X := by
  have he : displaced p P 0 X = X := by funext i; simp [displaced]
  rw [← he]
  exact hx.move p P hd

variable [Fintype ι] {q : ι → Label}

def read (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : α → ℕ)
    (q : ι → Label) (x : α → ι → Site) (a : α) := kernel ν (2^(v a)) q (x a)

theorem Sequence.cost (h : Sequence ν η f v) (q : ι → Label) (hi : Function.Injective X)
    (hc : Cuts p P u X 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : α → ι → Site, Lift f v x X →
      ∀ᶠ a in f, ∀ m : ℕ,
        |read ν v q x a - kernel ν (2^(v a)) q (Word.splitSites p.n P (-(m:ℤ)) (x a))| ≤
        K * ((m:ℝ)/2^(v a)) := by
  obtain ⟨C,_,Q,hQ,hC⟩ := h.regular
  obtain ⟨t,ht,ht',hg,hcut⟩ := choose hi hc
  refine ⟨max 1 (Word.shiftCost C η t q P),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro x hx
  filter_upwards [hQ,h.grows.eventually (Word.shifts_on h.free hC ht ht' q P),
    hx.gap hg,hx.cut hcut] with a hs he h₁ h₂ m
  exact (he hs p.n _ _ h₁ h₂ m).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial
end
