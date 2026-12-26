module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Graph

/-! Merging the four transfers with the distinguished plane suffices for the fixed-center limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange

open Filter MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange mean_add mean_sub mean_const_mul mean_neg mean_const mean_mono continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Closure (q p slack power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {H ρ F G : (V → Spin N) → ℝ} {u v : E → V} {J s : E → ℝ}
  {c D ε Λ : ℝ}

variable {P : Family N (Fin 5)}

variable [DecidableEq V] {l : ℕ} {t : ℝ}

open Moderate (planar)
open Moderate.Coupling (Distinct)
variable {a b a' b' : Fin N} {A : Cost N D} {B : ℝ}

open Large (action prismMap uniform rate side prismGain torusGain)
open Large.Charge (pairFamily)
open Moderate.Closure (source_ne_target degree_le)
variable {i j : Fin N} {β : ℝ}

/-- A transfer bound on the two distinguished radii with the height limit taken first. -/
def Transfers (β : ℝ) (i j : Fin N) (A : Cost N (6*β)) : Prop :=
  ∃ C > (0:ℝ), ∃ T > (0:ℝ), ∀ t : ℝ, 0 < t → t < T → ∀ l : ℕ, Closure.scale l t ≤ 1 →
    ∀ᶠ k in atTop, ∀ᶠ a in atTop,
      let n := side a
      let M := side k
      let P := prismMap n M
      let w := Closure.scale l t
      ∀ z y z' y' : Fin N, Distinct z y z' y' →
        A.Pair Prod.fst (Large.target P) (fun _ => β) (fun e => t * uniform e) l t
          (slack * torusGain β P i j (fun e => w * uniform e) + C*t^power*(n * M^2))
            z y z' y'

theorem network (hβ : 0 < β) {n M : ℕ} [NeZero n] [NeZero M] (hn : 2 ≤ n) (hM : 2 ≤ M) :
    Network Prod.fst (Large.target (prismMap n M)) (fun _ => β) (6*β) :=
  ⟨source_ne_target hn hM,fun _ => hβ.le,degree_le hβ.le _,by positivity⟩

theorem Transfers.comparison {A : Cost N (6*β)} (h : Transfers β i j A)
    (hN : 10 ≤ N.val) (hβ : 0 < β) (hij : i ≠ j) : Closure.Comparison β i j hN := by
  obtain ⟨C,hC,T,hT,hh⟩ := h
  refine ⟨16*C+8,by positivity,min T (1/2),lt_min hT (by norm_num),?_⟩
  intro t ht htt l hw
  have hs : ∀ᶠ k in atTop, 2 ≤ side k := Large.tendsto_side.eventually (eventually_ge_atTop 2)
  filter_upwards [hs,hh t ht (htt.trans_le (min_le_left _ _)) l hw] with k hk h₀
  filter_upwards [hs,h₀] with a ha h₁

  let T' := ZMod (side a) × ZMod (side k) × ZMod (side k)
  have hc : (Fintype.card T':ℝ) = side a * (side k:ℝ)^2 := by
    simp only [T',Fintype.card_prod,ZMod.card]
    push_cast
    ring
  have he : (fun e : T' × Fin 3 => 2*(p*(2^l*(t*uniform e)))) =
      (fun e => Closure.scale l t * uniform e) := by
    funext e; unfold Closure.scale; ring
  let P := pairFamily 5 (N := N) hN
  have hg := reduce (s := fun e => t * uniform e) (l := l) (A := A) (C := C)
    (network hβ ha hk) P ht (htt.le.trans (min_le_right _ _)) hij
  rw [← Large.Plane.action_eq,he,hc] at hg
  exact hg h₁

theorem free_of_transfer {A : Cost N (6*β)} (h : Transfers β i j A)
    (hN : 10 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j) :
    IsFreeBoundaryState β (isotropicState N β) :=
  (h.comparison hN hβ hij).free hβ hz hij

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange
end
