module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Division
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Rate

/-! The three geometric inputs to the rate estimate. All
conditions are tested only at dyadic depths actually used in the
subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Set Real

def scale (h : ℝ) (j : ℕ) := h/(2:ℝ)^j

structure Valid (h : ℝ) (k j : ℕ) (w : ℝ) : Prop where
  span : h ∈ Ioc 0 (1/1000)
  depth : 1 ≤ k
  level : j ≤ k
  fits : Bow.Fits (scale h j) w (clearance j)

def Nodes := ∀ h k j w, Valid h k j w → j < k → ∀ i < 2^j,
  Division (scale h j) w (clearance j) (pitch h k)
    (mark j i) (mark (j+1) (2*i+1)) (mark j (i+1))

def Endpoints := ∀ h k w, Valid h k k w → ∀ i < 2^k,
  Long (scale h k) w (clearance k)
    (piece (pitch h k) (mark k (i+1))) (piece (pitch h k) (mark k i))

def Hinges := ∀ h k j w, Valid h k j w → j < k →
  Long (scale h j) w (clearance j)
    (fun z => arm z (span z.1 h (j+1)) π)
    (fun z => arm z (span z.1 h (j+1)) 0)

def Charge (h : ℝ) (k j : ℕ) (F : Readout) (A : ℝ) :=
  (j < k → Bounds A (hinge F h j)) ∧
  (j < k → ∀ i < 2^j, Branch F h k j i (8*A)) ∧
  (j = k → ∀ i < 2^k, Last F h k i A)

theorem conditional {β w l : ℝ} {P : Readout → ℝ → Prop} {B : Prop}
    (h : B → Promise β w l P) :
    Promise β w l (fun F A => B → P F A) :=
  (Requires.imp h).mono fun _ he F A ha hf hb => he hb F A ha hf

theorem each {β w l : ℝ} {P : ℕ → Readout → ℝ → Prop}
    (h : ∀ i, Promise β w l (P i)) :
    Promise β w l (fun F A => ∀ i, P i F A) := by
  unfold Promise at h
  exact (Requires.all h).mono fun _ he F A ha hf i => he i F A ha hf

theorem quotation (hn : Nodes) (he : Endpoints) (ha : Hinges) {h w : ℝ} {k j : ℕ}
    (hv : Valid h k j w) :
    Promise (scale h j) w (clearance j) (Charge h k j) := by
  unfold Charge
  refine Promise.and (conditional fun hj => (ha _ _ _ _ hv hj).bound)
    (Promise.and (conditional fun hj => each fun i => conditional fun hi =>
      branch (hn _ _ _ _ hv hj i hi)) (conditional fun hj => each fun i => conditional fun hi => ?_))
  subst j
  exact (he _ _ _ hv i hi).bound.mono fun _ _ _ hh => commute hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
