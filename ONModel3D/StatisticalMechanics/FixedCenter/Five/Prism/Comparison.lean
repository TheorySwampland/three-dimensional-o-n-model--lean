module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism.Uniform

/-! A single graph comparison suffices for the fixed-origin result. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (prismMap action side target uniform torusGain)
open Moderate (planar)
open Moderate.Coupling (Distinct)
open Outer (Table weak strong fourth)
open Five.Path (gap radial)

variable {N : ℕ+} {a b c d : Fin N} {β t q : ℝ}


open Exchange (Cost high)
open Closure (p slack power scale)
variable {D : ℝ}

def raised {E : Type} (s : E → ℝ) (l : ℕ) (e : E) := 2*p*(2^l*s e)

/-- Uniform transfer from one plane to a second before the five simultaneous rotations. -/
def Comparison (A : Cost N D) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧ ∃ T : ℝ, 0 < T ∧
    ∀ t : ℝ, 0 < t → t < T → t ≤ 1 → ∀ l : ℕ, scale l t ≤ 1 →
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (P : Table N V E),
      Network P.u P.v P.J D → (∀ e, |P.s e| ≤ t) → P.Test C t →
      A.Pair P.u P.v P.J P.s l t
        (slack * Large.gain P.u P.v P.J P.a P.b P.H (raised P.s l) +
          B*t^power*Fintype.card V) P.a P.b P.c P.d

variable {i j : Fin N}

theorem Comparison.transfers {A : Cost N (6*β)} (h : Comparison A) (hN : 10 ≤ N.val)
    (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j) :
    Exchange.Transfers β i j A := by
  obtain ⟨C,hC,hu⟩ := uniform_test hN hβ hz
  obtain ⟨B,hB,T,hT,hv⟩ := h C hC
  refine ⟨B,hB,min T 1,lt_min hT one_pos,fun t ht htt l hl => ?_⟩
  have hs : ∀ᶠ k in atTop, 2 ≤ side k := Large.tendsto_side.eventually (eventually_ge_atTop 2)
  have ht' := htt.le.trans (min_le_right _ _)
  filter_upwards [hs,hu t ht ht'] with k hk hu
  filter_upwards [hs,hu] with m hm hh
  dsimp only
  intro a b c d hd
  let P := pair hβ hd t (side m) (side k)
  have hn := net hβ hd hm hk t
  have hx := hv t ht (htt.trans_le (min_le_left _ _)) ht' l hl P hn (twist hβ hd ht.le)
    (hh a b c d hd)
  have he : raised P.s l = fun e => scale l t * uniform e := by
    funext e
    change 2*p*(2^l*(t*uniform e)) = (2:ℝ)^l*(2*p*t)*uniform e
    ring
  have hc : (Fintype.card (Site (side m) (side k)) : ℝ) = side m * (side k:ℝ)^2 := by
    simp only [Site,Fintype.card_prod,ZMod.card]
    push_cast
    ring
  rw [hc,he] at hx
  rw [show Large.gain P.u P.v P.J P.a P.b P.H (fun e => scale l t * uniform e) =
      torusGain β (prismMap (side m) (side k)) i j (fun e => scale l t * uniform e) by
    rw [torusGain,Large.Plane.action_eq]
    exact Exchange.same_gain P.ferro hd.ab hij P.u P.v _] at hx
  exact hx

theorem Comparison.free {A : Cost N (6*β)} (h : Comparison A) (hN : 10 ≤ N.val)
    (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) := by
  obtain ⟨i,j,hij⟩ : ∃ i j : Fin N, i ≠ j :=
    ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩
  exact Exchange.free_of_transfer (h.transfers hN hβ hz hij) hN hβ hz hij

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism
end
