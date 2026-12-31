module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Variation

/-! The comparison paths require only three terminal tables.
Taking postprocessings before summation is harmless even for
a signed Taylor prediction of the complete record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open Reference (Letters)
open Meet.Mixing (mean)
open scoped Classical

namespace Panel
variable {A X σ Y : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype Y]
    {T : Panel A} {i : T.I}
    (U : ℤ → Reference.Expansion σ A X) (s : σ) (n : ℤ)
    (p : Letters A) (x : X)

local notation "G" => Profile.test U s n
local notation "P" => mean p (sites T)

variable (L : Lens T i Y)
    (hq : T.Positive (base ∘ Profile.test U s n)) (hu : T.Positive (mean p T.sites))
local notation "W" => T.ordinary G P (test_graded U s n) hq hu

variable {S : Finset Site} {Ω : Type}

def tested (a : Finset Ω) (f : Ω → (↥S → A) → ℝ) (m : ℕ) :=
  Meet.Sparse.variation a (fun o => mean p S (f o)) (fun o => WordJet.read m (G (f o) x))

theorem postprocess {R : Type} (r : Finset R) (a : Finset Ω) (f : Ω → (↥S → A) → ℝ)
    (m : ℕ) (K : R → Ω → ℝ) (b d : R → ℝ)
    (hb : ∀ o ∈ a, mean p S (f o) = ∑ t ∈ r, b t * K t o)
    (hd : ∀ o ∈ a, WordJet.read m (G (f o) x) = ∑ t ∈ r, d t * K t o)
    (hn : ∀ t ∈ r, ∀ o ∈ a, 0 ≤ K t o) (hs : ∀ t ∈ r, ∑ o ∈ a, K t o ≤ 1) :
    tested U s n p x a f m ≤ Meet.Sparse.variation r b d := by
  refine le_trans (le_of_eq ?_) (Meet.Sparse.postprocess r a K b d hn hs)
  exact sum_congr rfl fun o ho => by simp only [hb o ho,hd o ho]

variable {m : ℕ} {K ε : ℝ}

def Lens.tests :=
  (fun y : Y × Bool => L.joint y.1 y.2)

theorem raw_of_tests (hY : T.I → Type) [∀ j, Fintype (hY j)]
    (L : ∀ j, Lens T j (hY j)) (h₀ : 0 ≤ ε)
    (h : tested U s n p x T.atoms T.joint m ≤ ε)
    (hb : ∀ j ∈ T.legs, ∀ b, |(base (G (T.pair j)))⁻¹ * (L j).product b| ≤ K)
    (hm : ∀ j ∈ T.legs, ∀ b, |(Real.sqrt (base (G (T.pair j))))⁻¹ * (L j).mark b| ≤ K)
    (h₁ : ∀ j ∈ T.legs, tested U s n p x univ (L j).tests m ≤ ε)
    (h₂ : ∀ j ∈ T.legs, tested U s n p x univ (L j).pair m ≤ ε) :
    ((W).table x).Raw m K (2*ε) := by
  rw [two_mul]
  refine raw U s n p x hq hu (h.trans (le_add_of_nonneg_right h₀)) ?_
  intro j hj
  refine ⟨_,inferInstance,L j,hb j hj,hm j hj,add_le_add ?_ (h₂ j hj)⟩
  have he := h₁ j hj
  rw [tested,Meet.Sparse.variation,Fintype.sum_prod_type] at he
  exact he

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
