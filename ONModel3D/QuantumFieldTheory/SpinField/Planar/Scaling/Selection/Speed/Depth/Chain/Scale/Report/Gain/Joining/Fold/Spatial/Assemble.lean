module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope

/-! Assemble all chosen scalar tests into one local test. Its Taylor coefficients
retain the high moment while its error is read in the requested moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

open Filter

variable {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {T : ℕ → ℕ} {u : ℕ → ℕ → Letters A} {W : ℕ → X → ℕ → ℕ → Rule A}
    {G : ℕ → ℕ → Test A N} {d t z L : ℕ} {γ : ℝ}

open WordJet PowerSeries
open Recovery.Letter (Word)
open Meet.Taylor (table)

def parts (g : ℕ → Word A N → Direction) (i d : ℕ) : Test A N :=
  fun x => coeff d (g i x)

variable {g : ℕ → Word A N → Direction}

theorem starts_jet {hn : n ≤ N} {g₀ : Word A n → Direction} (hp : ∀ S x, 0 < entries p S x)
    (hr : 0 < r) (h : g 0 = crop hn g₀) (hG : BoundedJet (table p hp (box N)) k r D (g 0)) :
    Starts p (parts g) hn (k+1) r D :=
  fun d hd => ⟨from_jet hp hr hG d (Nat.le_of_lt_succ hd),fun x => coeff d (g₀ x),by unfold parts; rw [h]; rfl⟩

theorem assemble {v : ℕ → Letters A} {hm : m ≤ N}
    (h : Prefix v (parts g) hm t (k+1) r H E) {i : ℕ} (hi : i ≤ t) :
    ∃ f : Word A m → Direction, Word.Fold.Potential.Posterior.Envelope (v i) k (2*r) H f ∧
      Word.Fold.Potential.Posterior.Envelope (v i) k r (E * H) (g i - crop hm f) := by
  choose z hz he using fun d : Fin (k+1) => h i hi d.val d.isLt
  let f (x : Word A m) : Direction :=
    PowerSeries.mk fun d => if h : d < k+1 then z ⟨d,h⟩ x else 0
  have hf (d : ℕ) (hd : d ≤ k) (x : Word A m) :
      coeff d (f x) = z ⟨d,Nat.lt_succ_of_le hd⟩ x := by
    unfold f
    rw [coeff_mk,dite_eq_left (Nat.lt_succ_of_le hd)]
  refine ⟨f,fun d hd => ?_,fun d hd => ?_⟩
  · simp only [hf d hd]
    exact hz ⟨d,Nat.lt_succ_of_le hd⟩
  simp only [crop,Pi.sub_apply,Function.comp_apply,map_sub,hf d hd]
  exact he ⟨d,Nat.lt_succ_of_le hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
