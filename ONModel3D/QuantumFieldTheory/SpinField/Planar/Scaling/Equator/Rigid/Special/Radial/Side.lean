module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Causal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Locality of a point field for coordinate half planes is enough. The net is
restricted to these half planes, and other regions keep only the operators of
the empty region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Set UniqueCFT.Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : ℝ × ℂ → Motion E}

/-- The four half planes at distance L from the origin along the coordinate axes. -/
def side (i : Fin 4) (L : ℝ) : Set ℂ := {y | L < ![y.re,-y.re,y.im,-y.im] i}

theorem side_open (i : Fin 4) (L : ℝ) : IsOpen (side i L) := by
  fin_cases i
  · exact isOpen_lt continuous_const Complex.continuous_re
  · exact isOpen_lt continuous_const Complex.continuous_re.neg
  · exact isOpen_lt continuous_const Complex.continuous_im
  · exact isOpen_lt continuous_const Complex.continuous_im.neg

theorem side_norm {i : Fin 4} {L : ℝ} {y : ℂ} (h : y ∈ side i L) : L ≤ ‖y‖ := by
  fin_cases i
  · exact (le_of_lt h).trans ((le_abs_self _).trans (Complex.abs_re_le_norm y))
  · exact (le_of_lt h).trans ((neg_le_abs _).trans (Complex.abs_re_le_norm y))
  · exact (le_of_lt h).trans ((le_abs_self _).trans (Complex.abs_im_le_norm y))
  · exact (le_of_lt h).trans ((neg_le_abs _).trans (Complex.abs_im_le_norm y))

/-- Only the coordinate half planes keep their operators. -/
def sided (net : Set ℂ → VonNeumannAlgebra E) (D : Set ℂ) : VonNeumannAlgebra E := by
  classical
  exact if ∃ i L, 0 < L ∧ D = side i L then net D else net ∅

theorem sided_eq (net : Set ℂ → VonNeumannAlgebra E) (i : Fin 4) {L : ℝ} (hL : 0 < L) :
    sided net (side i L) = net (side i L) := by
  classical
  exact ite_eq_left ⟨i,L,hL,rfl⟩

/-- Locality for the coordinate half planes gives locality for the restricted net. -/
theorem local_of_side {κ : ℝ → E →L[ℂ] E} {ι : Type*} (g : Germ R κ ι)
    {net : Set ℂ → VonNeumannAlgebra E} (hm : ∀ D, IsOpen D → net ∅ ≤ net D)
    (hg : ∀ k, ∀ L > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Set ℂ, IsOpen D →
      ((∀ y ∈ D, L ≤ y.re) ∨ (∀ y ∈ D, y.re ≤ -L) ∨ (∀ y ∈ D, L ≤ y.im) ∨ ∀ y ∈ D, y.im ≤ -L) →
      ∀ B ∈ net D, ∀ a ≥ L, ∀ c ≥ L, ∀ s ∈ Ioc (0:ℝ) L,
        ‖g.op k (a + s) s * B * κ c - κ a * B * g.op k s (s + c)‖ ≤ C * s * ‖B‖) :
    g.Local (sided net) := by
  classical
  intro k L hL
  obtain ⟨C,hC,hb⟩ := hg k L hL
  refine ⟨C,hC,fun D hD hd B hB a ha c hc s hs => ?_⟩
  by_cases h : ∃ i L, 0 < L ∧ D = side i L
  · obtain ⟨i,l,hl,rfl⟩ := h
    rw [sided_eq net i hl] at hB
    have hLl : L ≤ l := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hv : (0:ℝ) ≤ l + ε := by positivity
      let y : ℂ := ![((l + ε : ℝ) : ℂ),-((l + ε : ℝ) : ℂ),((l + ε : ℝ) : ℂ) * Complex.I,
        -(((l + ε : ℝ) : ℂ) * Complex.I)] i
      have hy : y ∈ side i l := by fin_cases i <;> simp [y,side,hε]
      have hn : ‖y‖ = l + ε := by
        fin_cases i <;> simp only [y,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val,
          Matrix.cons_val_zero,Matrix.cons_val_one,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
          Real.norm_of_nonneg hv]
      rw [← hn]
      exact hd y hy
    refine hb _ hD ?_ B hB a ha c hc s hs
    fin_cases i
    · exact Or.inl fun y hy => hLl.trans (le_of_lt hy)
    · exact Or.inr (Or.inl fun y hy => by have h : l < -y.re := hy; linarith)
    · exact Or.inr (Or.inr (Or.inl fun y hy => hLl.trans (le_of_lt hy)))
    · exact Or.inr (Or.inr (Or.inr fun y hy => by have h : l < -y.im := hy; linarith))
  · have hB' : B ∈ net ∅ := by rwa [sided,ite_eq_right h] at hB
    exact hb (side 0 L) (side_open 0 L) (Or.inl fun y hy => le_of_lt hy) B (hm _ (side_open 0 L) hB')
      a ha c hc s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
