module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Ratio

/-! The finite exponential and normalized posterior preserve
polynomial moment growth and rapid agreement, order by order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}

abbrev Potential (ι : Type*) (hk : K.push q = q) :=
  ℕ → (ι →₀ ℕ) → regular hk

def exponential (e : Estimates hk) (h : Potential ι hk) (h₀ : ∀ n, h n 0 = 0) (n : ℕ) :=
  boltzmann e (h n) (h₀ n)

def response (w : ℕ → Density ι e) (S : ℕ → Finset Site) (f : ℕ → regular hk)
    (d : ι →₀ ℕ) (n : ℕ) : regular hk := read (w n) (S n) (f n) d

variable {h g : Potential ι hk} {w w' : ℕ → Density ι e}
    {f f' : ℕ → regular hk}

theorem moderate_entry (e : Estimates hk) (h₀ : ∀ n, h n 0 = 0)
    (hh : ∀ d, Moderate (fun n => h n d)) :
    ∀ d, Moderate (fun n => (exponential e h h₀ n).entry d) :=
  boltzmann_induction e h h₀ (fun _ => Moderate) (Moderate.const _) (fun _ => Moderate.zero _)
    (fun _ _ _ => Moderate.add) (fun _ _ _ _ => Moderate.product)
    (fun _ c _ hf => hf.smul c) hh

theorem close_entry (e : Estimates hk) (h₀ : ∀ n, h n 0 = 0) (g₀ : ∀ n, g n 0 = 0)
    (hh : ∀ d, Moderate (fun n => h n d))
    (hg : ∀ d, Close (fun n => h n d) (fun n => g n d)) :
    ∀ d, Close (fun n => (exponential e h h₀ n).entry d)
      (fun n => (exponential e g g₀ n).entry d) := by
  let U (j : Bool × ℕ) := if j.1 then h j.2 else g j.2
  have hu (j : Bool × ℕ) : U j 0 = 0 := by
    unfold U
    split
    · exact h₀ _
    exact g₀ _
  let P (_ : ι →₀ ℕ) (v : Bool × ℕ → regular hk) :=
    Moderate (fun n => v (true,n)) ∧ Close (fun n => v (true,n)) (fun n => v (false,n))
  have hb := boltzmann_induction e U hu P
    ⟨Moderate.const _,Close.refl _⟩ (fun _ => ⟨Moderate.zero _,Close.refl _⟩)
    (fun _ _ _ ha hb => ⟨ha.1.add hb.1,ha.2.add hb.2⟩)
    (fun _ _ _ _ ha hb => ⟨ha.1.product hb.1,ha.2.product hb.2 ha.1 hb.1⟩)
    (fun _ c _ ha => ⟨ha.1.smul c,ha.2.smul c⟩) (fun d => ⟨hh d,hg d⟩)
  exact fun d => (hb d).2

theorem moderate_response (S : ℕ → Finset Site)
    (hw : ∀ d, Moderate (fun n => (w n).entry d)) (hf : Moderate f) (d : ι →₀ ℕ) :
    Moderate (response w S f d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    unfold response
    simp_rw [recursion _ _ _ d]
    exact (((hw d).product hf).observe e S).sub
      (Moderate.sum (earlier d) (fun x => productSeq
        (observe e S (fun n => (w n).entry x.1)) (response w S f x.2))
        (fun x hx => ((hw _).observe e S).product (ih x.2 (earlier_mem hx).2)))

theorem close_response (S : ℕ → Finset Site)
    (hw : ∀ d, Moderate (fun n => (w n).entry d)) (hf : Moderate f)
    (hz : ∀ d, Close (fun n => (w n).entry d) (fun n => (w' n).entry d))
    (he : Close f f') (d : ι →₀ ℕ) :
    Close (response w S f d) (response w' S f' d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    unfold response
    simp_rw [recursion _ _ _ d]
    refine (((hz d).product he (hw d) hf).observe e S).sub
      (Close.sum (earlier d)
        (fun x => productSeq (observe e S (fun n => (w n).entry x.1)) (response w S f x.2))
        (fun x => productSeq (observe e S (fun n => (w' n).entry x.1)) (response w' S f' x.2))
        (fun x hx => ?_))
    exact ((hz _).observe e S).product (ih x.2 (earlier_mem hx).2)
      ((hw _).observe e S) (moderate_response S hw hf x.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
