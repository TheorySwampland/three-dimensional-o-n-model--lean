module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Trail
import Mathlib.Tactic.Ring

/-! Exact transitions of auxiliary reports. A private step can
be applied independently in every child or in just the second part
of a pair, keeping the other observation unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open Finset
open UniqueCFT.Report (Law)
open Carrier.Tier (aux)
open scoped Classical

variable {W X A B C I : Type} [Fintype A] [Fintype B] [Fintype C]

def Next (K : W → Law A) (J : W → Law B) : Prop :=
  ∃ D : Level A B, aux K D = J

def pair (K : W → Law A) (J : W → Law B) (w : W) := (K w).pair (J w)

variable {K : W → Law A} {J : W → Law B}

theorem positive [Nonempty A] (D : A → Law B)
    (h : ∀ w, (K w).bind D = J w) : Next K J := by
  refine ⟨⟨fun a b => (D a).mass b,fun a b => ((D a).positive _).le,
    fun a => (D a).total,fun b => ⟨Classical.arbitrary A,(D _).positive b⟩⟩,?_⟩
  exact funext h

def hold (C : Type) [Fintype C] (D : Level A B) : Level (C × A) (C × B) where
  prob x y := if x.1 = y.1 then D.prob x.2 y.2 else 0
  nonneg _ _ := by split; exact D.nonneg ..; exact le_rfl
  total x := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [D.total]
  reached y := by
    obtain ⟨a,ha⟩ := D.reached y.2
    exact ⟨(y.1,a),by simpa using ha⟩

theorem Next.keep (h : Next K J) (T : W → Law C) : Next (pair T K) (pair T J) := by
  obtain ⟨D,rfl⟩ := h
  refine ⟨hold C D,funext fun w => ?_⟩
  ext y
  simp only [aux,pair,Law.pair,hold,Fintype.sum_prod_type]
  rw [sum_comm]
  simp [mul_ite,mul_assoc,mul_sum]

theorem forget [Nonempty A] (T : W → Law C) (K : W → Law A) :
    Next (pair T K) T := by
  refine ⟨⟨fun x y => if x.1 = y then 1 else 0,fun x y => ?_,fun x => by simp,
    fun y => ⟨(y,Classical.arbitrary A),by simp⟩⟩,funext fun w => ?_⟩
  · split <;> simp
  ext y
  simp [aux,pair,Law.pair,Fintype.sum_prod_type,mul_ite,← mul_sum,Law.total]

def parallel (I : Type) [Fintype I] [DecidableEq I] (D : Level A B) :
    Level (I → A) (I → B) where
  prob x y := ∏ i, D.prob (x i) (y i)
  nonneg x y := prod_nonneg fun i _ => D.nonneg (x i) (y i)
  total x := by
    rw [← Fintype.prod_sum (fun i b => D.prob (x i) b)]
    simp [D.total]
  reached y := by
    choose x hx using fun i => D.reached (y i)
    exact ⟨x,prod_pos fun i _ => hx i⟩

theorem Next.parallel [Fintype I] [DecidableEq I] (h : Next K J) (u : X → I → W) :
    Next (fun x => Law.array (fun i => K (u x i))) (fun x => Law.array (fun i => J (u x i))) := by
  obtain ⟨D,rfl⟩ := h
  refine ⟨Path.parallel I D,funext fun x => ?_⟩
  ext y
  exact Law.array_factor (fun i => K (u x i)) (fun i a => D.prob a (y i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
