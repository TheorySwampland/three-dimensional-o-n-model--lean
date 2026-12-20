module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.MarkedIntegral

/-! Use a fixed order for the four open variables so the matrix of
observable integrals is independent of the number of other factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory Matrix

variable {V κ : Type}

def openReading (r t : Fin 4) (u v : Rotor) : ℂ :=
  if r = t then 0 else
    symbol (1 = r ∨ 1 = t) (¬(0 = r ∨ 0 = t)) u *
      symbol (3 = r ∨ 3 = t) (¬(2 = r ∨ 2 = t)) v

theorem continuous_openReading (r t : Fin 4) (i j : V) :
    Continuous (fun ω : V → Rotor => openReading r t (ω i) (ω j)) := by
  unfold openReading
  by_cases h : r = t
  · simp only [h,ite_true]
    exact continuous_const
  · simp only [h,ite_false]
    exact ((continuous_symbol _ _).comp (continuous_apply i)).mul
      ((continuous_symbol _ _).comp (continuous_apply j))

namespace Term

def freePin (κ : Type) : Fin 4 → Port (Option κ) := ![y none,x none,Y none,X none]

theorem freePin_injective (κ : Type) : Function.Injective (freePin κ) := by
  intro r t
  fin_cases r <;> fin_cases t <;> simp [freePin,x,y,X,Y,pin]

def freeCopy (κ : Type) (r : Fin 4) := flipEmbedding (freePin κ r)

theorem freeCopy_injective (κ : Type) : Function.Injective (freeCopy κ) :=
  flipEmbedding.injective.comp (freePin_injective κ)

variable [DecidableEq κ]

theorem freePin_mem (r : Fin 4) :
    freePin κ r ∈ ({x none,y none,X none,Y none} : Finset (Port (Option κ))) := by
  fin_cases r <;> simp [freePin]

theorem markedSymbol_pair {r t : Fin 4} (h : r ≠ t) (u v : Rotor) :
    markedSymbol {freePin κ r,freePin κ t} u v = openReading r t u v := by
  have hx : x none = freePin κ 1 := rfl
  have hy : y none = freePin κ 0 := rfl
  have hX : X none = freePin κ 3 := rfl
  have hY : Y none = freePin κ 2 := rfl
  simp only [markedSymbol,hx,hy,hX,hY,Finset.mem_insert,Finset.mem_singleton,
    (freePin_injective κ).eq_iff,openReading,h,ite_false]

end Term

variable [Fintype V] (i j : V) (w : V → Profile)

def openMatrix (F : (V → Rotor) → ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r t => (∫ ω, openReading r t (ω i) (ω j) * F ω ∂productLaw w).re

namespace Term

variable [Fintype κ] (G : κ → Term V)

theorem openMatrix_approximant [DecidableEq κ] [DecidableEq V] (hn : ∀ k, (G k).Neutral)
    (s : ℝ) : openMatrix i j w (approximant G s) =
      (hess (twoSite G i j w s)).submatrix (freeCopy κ) (freeCopy κ) := by
  ext r t
  rw [openMatrix,Matrix.of_apply,Matrix.submatrix_apply]
  by_cases h : r = t
  · subst t
    simp [openReading]
  rw [hess_apply _ ((freeCopy_injective κ).ne h)]
  have hs : ({freePin κ r,freePin κ t} : Finset (Port (Option κ))) ⊆
      {x none,y none,X none,Y none} :=
    Finset.insert_subset_iff.mpr ⟨freePin_mem r,Finset.singleton_subset_iff.mpr (freePin_mem t)⟩
  have he := integral_markedSymbol G i j w hn s hs
  simp only [markedSymbol_pair h,Finset.map_insert,Finset.map_singleton] at he
  rw [he,Complex.ofReal_re]
  rfl

theorem openMatrix_regular (hg : ∀ k, (G k).Admissible) (hn : ∀ k, (G k).Neutral)
    {s : ℝ} (hs : 0 ≤ s) (hp : ∀ k, s * (G k).cap ≤ 1) :
    OnePositive (openMatrix i j w (approximant G s)) ∧
      ∀ r t, 0 ≤ openMatrix i j w (approximant G s) r t := by
  classical
  rw [openMatrix_approximant i j w G hn]
  have h := twoSite_hess G i j w hg hn hs hp
  exact ⟨h.1.submatrix _,fun _ _ => hess_nonneg h.2 _ _⟩

end Term

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
