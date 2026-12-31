module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Profile

/-! Put the finite jets at their positive degrees. The invariant
potentials start at zero and the laws start at the physical average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

open Reference.Action Reference.Action.Series
open Meet.Restart.Layer (average unitTest)

namespace Profile

variable {w : Data v D x U} (z : Profile w)

def H (j : ℤ) : Axis.Potential v :=
  ofFn fun d => Nat.casesOn (d ()) 0 (fun n => z.h n j)

def G (j : ℤ) : Axis.Law v :=
  ofFn fun d => Nat.casesOn (d ()) (average v.fixed) (fun n => z.g n j)

theorem origin (j : ℤ) : term 0 (z.H j) = 0 := rfl

theorem initial (j : ℤ) : term 0 (z.G j) = average v.fixed := rfl

theorem h_coeff (j : ℤ) (n : ℕ) :
    term (Finsupp.single () (n+1)) (z.H j) = z.h n j := by
  rw [H,term_ofFn,Finsupp.single_eq_same]

theorem g_coeff (j : ℤ) (n : ℕ) :
    term (Finsupp.single () (n+1)) (z.G j) = z.g n j := by
  rw [G,term_ofFn,Finsupp.single_eq_same]

theorem positive {d : Unit →₀ ℕ} (hd : d ≠ 0) : ∃ n : ℕ, d = Finsupp.single () (n+1) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show d () ≠ 0 from fun h =>
    hd (Finsupp.ext fun i => by cases i; exact h))
  exact ⟨n,Finsupp.ext fun i => by cases i; rw [Finsupp.single_eq_same,hn]⟩

theorem bounded (d : Unit →₀ ℕ) : Axis.Bounded v (fun j => term d (z.H j)) := by
  by_cases hd : d = 0
  · subst d
    intro k p _ γ _
    refine ⟨1,one_pos,fun j => ?_⟩
    simp only [origin]
    change Moment.size v.fixed k p 0 ≤ _
    have he (i : ℕ) : Moment.price v.fixed k p 0 i = 0 := by
      rw [Moment.price,map_zero,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),
        eLpNorm_zero,ENNReal.toReal_zero,mul_zero]
    simp only [Moment.size,he,tsum_zero,one_mul]
    exact (Real.exp_pos _).le
  obtain ⟨n,rfl⟩ := positive hd
  simp only [h_coeff]
  exact z.bound n

theorem priced (d : Unit →₀ ℕ) (hd : d ≠ 0) :
    Axis.Priced v (fun j => term d (z.G j)) := by
  obtain ⟨n,rfl⟩ := positive hd
  simp only [g_coeff]
  exact z.price n

theorem unit (j : ℤ) (d : Unit →₀ ℕ) (hd : d ≠ 0) :
    term d (z.G j) (unitTest v.estimates) = 0 := by
  obtain ⟨n,rfl⟩ := positive hd
  rw [g_coeff]
  have hu : unitTest v.estimates = inject v.fixed 0 1 :=
    Subtype.ext (Chain.Scale.Report.Gain.Carrier.Feedback.expand_one v.q (box 0)).symm
  rw [hu]
  obtain ⟨k,a,_,hb⟩ := w.backward n
  obtain ⟨C,_,hC⟩ := hb 1 one_pos
  refine tendsto_nhds_unique (z.law n j 0 1) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hC j] with i hi
  rw [sample_apply _ (Nat.zero_le _)]
  exact hi.zero.symm

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
