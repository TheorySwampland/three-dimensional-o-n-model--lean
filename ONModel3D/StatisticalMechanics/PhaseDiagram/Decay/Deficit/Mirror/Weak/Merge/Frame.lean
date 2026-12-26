module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Scale

/-! Use the two sides separately on the initial layers and all physical positions together above them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

/-- Parameters used only for testing separation below the switch. -/
def first (P : Param) (J : ℕ) (W : ℝ) := { P with J := J, L := W, ε := 1/10^6 }

theorem first_fits (hp : P.Fits) (hw : 1 ≤ W) (J : ℕ) : (first P J W).Fits :=
  ⟨hp.d,hp.K,hp.three,hp.order,hp.label,zero_lt_one.trans_le hw,hp.β,hp.ρ,
    by norm_num [first],hp.one,hp.norm,hp.gain⟩

variable [Fintype ι]

/-- The actual frame. Only its eligibility for renewal depends on the scale regime. -/
def switched (P : Param) (W : ℝ) (J : ℕ) (x : ι → Site) (A : Finset ι) : Frame ι where
  point := x
  rel _ _ := True
  near l := P.M ^ l
  free l := if l ≤ J then Merge.free (first P J W) x (Price.sides A) l
    else Model.Apart x ∅ (P.gap l)

variable {C : Finset (Option ι)} {i j : ι}

theorem close_iff (s : State ι) (C : Finset (Option ι)) (i j : ι) :
    Close (switched P W J x A) l s C i j ↔
      Close (Merge.frame (first P J W) x (Price.sides A)) l s C i j := by
  constructor <;> intro h <;> exact ⟨h.mem,h.left,h.right,h.ne,h.rel,h.near,h.time⟩

theorem step_first (h : Step (switched P W J x A) l s s') :
    Step (Merge.frame (first P J W) x (Price.sides A)) l s s' := by
  cases h with
  | last hc he => exact .last ((close_iff _ _ _ _).mp hc) he
  | merge hc he => exact .merge ((close_iff _ _ _ _).mp hc) he
  | split hc he => exact .split ((close_iff _ _ _ _).mp hc) he

theorem update_first (s : State ι) (hl : l ≤ J) :
    s.update (switched P W J x A) l = s.update (Merge.frame (first P J W) x (Price.sides A)) l := by
  have he (i : ι) : State.Free (switched P W J x A) l s i ↔
      State.Free (Merge.frame (first P J W) x (Price.sides A)) l s i := by
    simp only [State.Free,switched,ite_eq_left hl,Merge.frame]
  classical
  exact State.ext rfl (funext fun i => ite_congr (propext (he i)) (fun _ => rfl) (fun _ => rfl)) rfl

theorem early (h : Reach (switched P W J x A) 0 P.J (initial D) t s) (ht : t < J) :
    Reach (Merge.frame (first P J W) x (Price.sides A)) 0 J (initial D) t s := by
  induction h with
  | start => exact .start
  | step _ _ hs ih => exact .step (ih ht) ht (step_first hs)
  | next _ _ hn ih =>
    rw [update_first _ ht.le]
    exact .next (ih (by omega)) (by omega)
      fun C i j hc => hn C i j ((close_iff _ _ _ _).mpr hc)

omit [Fintype ι] in
theorem step_time {K : Frame ι} (h : Step K l s s') : s'.time = s.time := by
  cases h <;> rfl

omit [Fintype ι] in
theorem time_le {K : Frame ι} (h : Reach K 0 J (initial D) t s) (i : ι) : s.time i ≤ t := by
  induction h with
  | start => exact le_rfl
  | step _ _ h ih => rw [step_time h]; exact ih
  | next _ _ _ ih =>
    simp only [State.update]
    split <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
