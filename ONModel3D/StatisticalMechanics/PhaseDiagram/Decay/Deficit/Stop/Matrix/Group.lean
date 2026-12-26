module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Guard

/-! A row segment from the screened experiment with all endpoints past its last observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

namespace Setup

variable {E : Setup 𝒯 g m v}

open Schatten (live)

variable {act : ℕ → Record K → Prop} {δ D z : ℝ} {I : Mark R} {t : ℤ}

theorem order_pos (E : Setup 𝒯 g m v) (b : ι) : 0 < 𝒯.order b :=
  (by decide : 0 < 10).trans_le (E.first.trans (𝒯.range b).1)

theorem restrict_alive (E : Setup 𝒯 g m v) (I : Mark R) (b : ι) (q : ℕ)
    (a : Cell J K ↥(slab s w R))
    (ha : E.board.restrict I (family _ A R (𝒯.mirror b) (𝒯.order b)) (q+1) a ≠ 0) :
    q < Report.final a := (ite_ne_right_iff.mp ha).1.2

def Safe.segment (h : E.Safe act δ D) (b : ι)
    (hi : Within (I.label s w) t z R) (hz : 1/R ≤ z) (hz' : z ≤ 1)
    {l q : ℕ} (hl : (𝒯.start b).val ≤ l) (hq : q ≤ (𝒯.stop b).val) :
    Board.Segment E.board act I (roof D (𝒯.order b) z)
      (Tables (slab s w R) A R (𝒯.mirror b) ⟨0,E.order_pos b⟩ (band _ t z R)) where
  start := l
  stop := q
  row := E.board.restrict I (family _ A R (𝒯.mirror b) (𝒯.order b)) (q+1)
  proj := E.board.project_restrict _ _ _
  lay := Endpoint.lay ⟨𝒯.order b,Nat.lt_succ_of_le (𝒯.range b).2⟩
    (fun x => x.val) (fun x => share P.site m I q x.val)
  group := matrix A L R v (𝒯.mirror b) ⟨0,E.order_pos b⟩ (band _ t z R)
  lay_le := top_lay_le _ Subtype.val_injective fun _ => share_le _ _
  group_pos := matrix_pos _ _ _ _ _ _ _
  alive := E.restrict_alive I b q
  frozen_eq := by
    intro k hk ξ
    have he := E.restrict_alive I b q
    rw [E.lay_weight hi _ (E.order_pos b) (𝒯.range b).2 q] at he ⊢
    exact group_frozen (p := Report.table) (e := Report.final) (k := k)
      (j := fun x : Tables (slab s w R) A R (𝒯.mirror b) ⟨0,E.order_pos b⟩ (band _ t z R) => x.val)
      (t := fun x => (⟨𝒯.order b,x.val⟩ : Entry ↥(slab s w R)))
      ⟨𝒯.order b,Nat.lt_succ_of_le (𝒯.range b).2⟩ Subtype.val_injective
      (fun x => groupHeight A L R v x.val) (fun x => share P.site m I q x.val)
      (fun _ _ => rfl) (fun j => E.board.G j ξ)
      fun a ha => hk.trans (he a ha).le
  lift_eq := by
    intro k hk ξ
    have he := E.restrict_alive I b q
    rw [E.lay_weight hi _ (E.order_pos b) (𝒯.range b).2 q] at he ⊢
    exact group_lift (p := Report.table) (e := Report.final) (k := k)
      (j := fun x : Tables (slab s w R) A R (𝒯.mirror b) ⟨0,E.order_pos b⟩ (band _ t z R) => x.val)
      (t := fun x => (⟨𝒯.order b,x.val⟩ : Entry ↥(slab s w R)))
      ⟨𝒯.order b,Nat.lt_succ_of_le (𝒯.range b).2⟩ Subtype.val_injective
      (fun x => groupHeight A L R v x.val) (fun x => share P.site m I q x.val)
      (fun _ _ => rfl) (E.board.loss k ξ)
      fun a ha => hk.trans_lt (he a ha)
  stop_le := hq.trans_lt (𝒯.stop b).isLt
  shelter := h.shelter b _ t hz hz' hl hq

theorem full {β : ℝ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : Board.Segment E.board act I β Y) (k : Fin K) (ξ : Record K)
    (hk : live act k ξ) (hl : U.start ≤ k.val) (hu : k.val ≤ U.stop) :
    √(norm (7/2) (Schatten.lift Report.final U.row Report.table k (E.board.G k ξ))) ≤ √β := by
  obtain ⟨⟨M,_,hm,h₁⟩,_⟩ := U.shelter k ξ hk
  have h₂ := Schatten.norm_mono (by norm_num : (1:ℝ) ≤ 7/2)
    (U.group_pos _ (E.board.kernel k ξ)) (h₁ k le_rfl hl hu)
  have h₃ : Schatten.lift Report.final U.row Report.table k (E.board.G k ξ) =
      Schatten.frozen Report.final U.row Report.table (fun j => E.board.G j ξ) k := by
    ext a b
    simp only [Schatten.lift,Schatten.frozen,of_apply]
    by_cases ha : U.row a = 0
    · simp [ha]
    by_cases hb : U.row b = 0
    · simp [hb]
    have hk₁ := hu.trans_lt (U.alive _ ha)
    have hk₂ := hu.trans_lt (U.alive _ hb)
    rw [ite_eq_left ⟨hk₁,hk₂⟩,min_eq_left (le_min hk₁.le hk₂.le)]
  rw [h₃,U.frozen_eq k hu ξ]
  exact Real.sqrt_le_sqrt ((Schatten.norm_sandwich_le (by norm_num) U.lay_le _).trans
    (h₂.trans hm))

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
