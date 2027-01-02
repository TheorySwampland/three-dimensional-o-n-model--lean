module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Symmetry

/-! Lift both cylinders to one complete cube. Tests evaluated without moving the
grid, in particular the reference pair, agree at every degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Finset Reference PowerSeries WordJet
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Chain.Scale.Report.Gain.Carrier.Spin (carry carryWord)
open Meet.Reading (project)
open Actual.Ancestor
open Profile (test)
open Expense (Same)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X} {s j n k : ℕ}
    {S T : Finset Site} {a : Group3}

structure Transport (β : Group3 →* Equiv.Perm A) (a : Group3)
    (U : ℤ → Expansion ℕ A X) (s j k : ℕ) (S T : Finset Site) : Prop where
  fixed : ∀ (f : (↥S → A) → ℝ) (g : (↥T → A) → ℝ),
    (∀ ω : Site → A, g (fun z => ω z.val) = f (fun z => ω z.val)) →
    test U s (-(j:ℤ)) g = test U s (-(j:ℤ)) f
  moved : ∀ (f : (↥S → A) → ℝ) (g : (↥T → A) → ℝ) (c : ℝ),
    (∀ ω : Site → A, g (fun z => carry β a ω z.val) = c * f (fun z => ω z.val)) →
    ∀ x, Same k (test U s (-(j:ℤ)) g x) (C c * test U s (-(j:ℤ)) f x)

theorem Transport.plain (h : Transport β a U s j k S T)
    (f : (↥S → A) → ℝ) (g : (↥T → A) → ℝ)
    (he : ∀ ω : Site → A, g (fun z => carry β a ω z.val) = f (fun z => ω z.val)) (x : X) :
    Same k (test U s (-(j:ℤ)) g x) (test U s (-(j:ℤ)) f x) := by
  simpa only [map_one,one_mul] using h.moved f g 1 (fun ω => by rw [he,one_mul]) x

private theorem box_test (f : (↥(box n) → A) → ℝ) (x : X) :
    test U s (-(j:ℤ)) f x = Coordinate.reading (U (-(j:ℤ))) s x f := by
  ext i
  simp only [test,map_sum,coeff_C_mul,Profile.ray,Coordinate.reading,coeff_mk]

variable [Nonempty A]

omit [Fintype A] in
private theorem extend {S : Finset Site} (y : ↥S → A) :
    ∃ ω : Site → A, ∀ z : ↥S, ω z.val = y z :=
  ⟨fun i => if h : i ∈ S then y ⟨i,h⟩ else Classical.arbitrary A,
    fun z => dite_eq_left z.property⟩

theorem Transport.equal (he : S = T) : Transport β 1 U s j k S T := by
  subst T
  constructor
  · intro f g hf
    have e : g = f := by
      funext y
      obtain ⟨ω,hω⟩ := extend y
      simpa only [hω] using hf ω
    rw [e]
  intro f g c hg x i _
  have hc : carry β 1 = id := by
    funext ω z
    rw [carry,Prod.fst_one,inv_one,map_one,map_one]
    rfl
  have e (y : ↥S → A) : g y = c * f y := by
    obtain ⟨ω,hω⟩ := extend y
    simpa only [hc,id_eq,hω] using hg ω
  simp only [test,map_sum,coeff_C_mul,e,mul_sum,mul_assoc]

theorem Whole.transport (h : Whole β U s j n k) (hu : TreeJet.Consistent U s (-(j:ℤ)))
    (a : Group3) (hs : S ⊆ box n) (ht : T ⊆ box n) : Transport β a U s j k S T := by
  constructor
  · intro f g hf
    rw [hu ht,hu hs]
    congr 1
    funext y
    obtain ⟨ω,hω⟩ := extend y
    have hp {R : Finset Site} (hr : R ⊆ box n) : (fun z : ↥R => ω z.val) = project hr y :=
      funext fun z => hω ⟨z.val,hr z.property⟩
    simp only [Function.comp_apply]
    rw [← hp ht,← hp hs]
    exact hf ω
  intro f g c hg x i hi
  have e (y : ↥(box n) → A) :
      g (project ht (carryWord β a n y)) = c * f (project hs y) := by
    obtain ⟨ω,hω⟩ := extend y
    have hp : (fun z : ↥S => ω z.val) = project hs y :=
      funext fun z => hω ⟨z.val,hs z.property⟩
    have hq : (fun z : ↥T => carry β a ω z.val) = project ht (carryWord β a n y) := by
      funext z
      rw [carry,map_inv]
      exact congrArg (β a) (hω ((Recovery.Letter.Restart.Symmetry.digit a.1 n).symm
        ⟨z.val,ht z.property⟩))
    rw [← hp,← hq]
    exact hg ω
  rw [hu ht,hu hs,box_test,box_test,← h a i hi x (g ∘ project ht)]
  simp only [Coordinate.reading,coeff_mk,coeff_C_mul,Function.comp_apply,e,mul_sum,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
