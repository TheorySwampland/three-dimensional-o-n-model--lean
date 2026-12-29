module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Perturbation

/-! At any coordinate of degree one the normalized finite
posterior is a connected pair. The comparison is made on the
original multivariate potential before taking any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open LocalTest Insertion Insertion.Variation
open Meet.Restart.Layer (shiftMap average)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type} [DecidableEq ι] {e : Estimates hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

open MvPowerSeries Finset
open Meet.Restart.Layer (potential)

theorem prior {d : ι →₀ ℕ} (hd : d.degree = 1) : earlier d = {(d,0)} := by
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨he,hl⟩ := earlier_mem hz
    have hu := Finsupp.degree_strictMono hl
    rw [hd] at hu
    have h₀ := (Finsupp.degree_eq_zero_iff _).mp (Nat.lt_one_iff.mp hu)
    rw [h₀,add_zero] at he
    exact Prod.ext he h₀
  rintro rfl
  exact mem_erase.mpr ⟨fun he => by
    have ha : d = 0 := congrArg Prod.fst he
    rw [ha,map_zero] at hd
    exact Nat.zero_ne_one hd,mem_antidiagonal.mpr (add_zero _)⟩

theorem entry (e : Estimates hk) (h : Row ι hk) (h₀ : h 0 = 0)
    {d : ι →₀ ℕ} (hd : d.degree = 1) :
    (boltzmann e h h₀).entry d = h d := by
  have hn : d ≠ 0 := fun h => by rw [h,map_zero] at hd; exact Nat.zero_ne_one hd
  have hh : jet h 1 = 1 + generator h := by simp [jet,Finset.sum_range_succ]
  change coeff d (jet h d.degree) ⟨_,regular_one e⟩ = _
  rw [hd,hh,map_add,coeff_one,ite_eq_right hn,zero_add]
  exact (times_comm _ _).trans (LinearMap.congr_fun (multiply_one e) _)

theorem finite (e : Estimates hk) (h : Row ι hk) (h₀ : h 0 = 0)
    {d : ι →₀ ℕ} (hd : d.degree = 1) (n : ℕ) (S : Finset Site) (f : regular hk) :
    read (finiteWeights e h h₀ n) S f d =
      covariance (evaluation (finiteWeights e h h₀ n) S) f (potential hk n (h d)) 0 := by
  let w := finiteWeights e h h₀ n
  have h₁ : w.entry d = potential hk n (h d) := entry e _ _ hd
  have h₂ : evaluation w S 0 = finite_step e S :=
    (coeff_zero_eq_constantCoeff_apply _).trans (w.initial_read S)
  change read w S f d = covariance (evaluation w S) _ _ _
  rw [recursion,prior hd,sum_singleton,h₁,covariance,convolve,
    show antidiagonal (0 : ι →₀ ℕ) = {(0,0)} from rfl,sum_singleton]
  change _ - times _ (evaluation w S 0 f) = _ - times (evaluation w S 0 f) (evaluation w S 0 _)
  rw [h₂,times_comm (potential hk n (h d)),times_comm (finite_step e S (potential hk n (h d)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility
end
