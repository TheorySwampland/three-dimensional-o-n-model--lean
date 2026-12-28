module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Ray.Path
import Mathlib.Tactic.FinCases

/-! # Charge action on the strong radial limits -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray

open Filter Tier Grading
open scoped ContDiff InnerProductSpace Topology Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Action E}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : E →ₗᵢ[ℝ] H} {X : Module.End ℝ E}

def channel (R : Action E) (ι : E →ₗᵢ[ℝ] H) : Action (Path R ι) where
  D := applyWord .dil
  P i := applyWord (.raise i)
  K i := applyWord (.lower i)
  T i := applyWord (.axis i)

theorem channel_M (u : Path R ι) (i j : Fin 3) (r : ℝ) :
    ((channel R ι).M i j u).val r = R.M i j (u.val r) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem channel_D (u : Path R ι) (r : ℝ) :
    ((channel R ι).D u).val r = R.D (u.val r) := rfl

theorem channel_P (u : Path R ι) (i : Fin 3) (r : ℝ) :
    ((channel R ι).P i u).val r = R.P i (u.val r) := rfl

theorem channel_K (u : Path R ι) (i : Fin 3) (r : ℝ) :
    ((channel R ι).K i u).val r = R.K i (u.val r) := rfl

theorem channel_T (u : Path R ι) (i : Fin 3) (r : ℝ) :
    ((channel R ι).T i u).val r = R.T i (u.val r) := rfl

theorem channel_law (hr : R.Law) (ι : E →ₗᵢ[ℝ] H) : (channel R ι).Law := by
  constructor
  · exact fun i u => Subtype.ext (funext fun r => hr.dp i (u.val r))
  · exact fun i u => Subtype.ext (funext fun r => hr.dk i (u.val r))
  · exact fun i u => Subtype.ext (funext fun r => hr.dt i (u.val r))
  · intro i j u
    apply Subtype.ext
    funext r
    have h := hr.kp i j (u.val r)
    split_ifs at * <;> simpa [channel_P,channel_K,channel_D,channel_M] using h
  · exact fun i j u => Subtype.ext (funext fun r => hr.kk i j (u.val r))
  · intro i j k u
    apply Subtype.ext
    funext r
    have h := hr.mp i j k (u.val r)
    split_ifs at * <;> simpa [channel_P,channel_M] using h
  · intro i j k u
    apply Subtype.ext
    funext r
    have h := hr.rotateK i j k (u.val r)
    split_ifs at * <;> simpa [channel_K,channel_M] using h
  intro i j u
  apply Subtype.ext
  funext r
  simpa [channel_T,channel_M] using hr.bracket i j (u.val r)

def action (R : Action E) (ι : E →ₗᵢ[ℝ] H) : Action (Limit R ι) where
  D := induced ι .dil
  P i := induced ι (.raise i)
  K i := induced ι (.lower i)
  T i := induced ι (.axis i)

variable (hr : R.Law) (hb : R.Radial (Jet.pairing E))

include hr hb

theorem last_D (u : Path R ι) :
    (action R ι).D (last R ι u) = last R ι ((channel R ι).D u) :=
  induced_last hr hb .dil u

theorem last_P (i : Fin 3) (u : Path R ι) :
    (action R ι).P i (last R ι u) = last R ι ((channel R ι).P i u) :=
  induced_last hr hb (.raise i) u

theorem last_K (i : Fin 3) (u : Path R ι) :
    (action R ι).K i (last R ι u) = last R ι ((channel R ι).K i u) :=
  induced_last hr hb (.lower i) u

theorem last_T (i : Fin 3) (u : Path R ι) :
    (action R ι).T i (last R ι u) = last R ι ((channel R ι).T i u) :=
  induced_last hr hb (.axis i) u

theorem last_M (i j : Fin 3) (u : Path R ι) :
    (action R ι).M i j (last R ι u) = last R ι ((channel R ι).M i j u) := by
  fin_cases i <;> fin_cases j <;> simp [Action.M,last_T hr hb]

theorem action_law (ι : E →ₗᵢ[ℝ] H) : (action R ι).Law := by
  have hl := channel_law hr ι
  constructor
  · intro i y
    obtain ⟨J,rfl⟩ := represent y
    rw [last_P hr hb,last_D hr hb,last_D hr hb,last_P hr hb,hl.dp,map_add]
  · intro i y
    obtain ⟨J,rfl⟩ := represent y
    rw [last_K hr hb,last_D hr hb,last_D hr hb,last_K hr hb,hl.dk,map_sub]
  · intro i y
    obtain ⟨J,rfl⟩ := represent y
    rw [last_T hr hb,last_D hr hb,last_D hr hb,last_T hr hb,hl.dt]
  · intro i j y
    obtain ⟨J,rfl⟩ := represent y
    simp only [last_D hr hb,last_P hr hb,last_K hr hb,last_M hr hb]
    rw [hl.kp]
    split_ifs <;> simp only [map_add,map_smul,map_sub,map_zero]
  · intro i j y
    obtain ⟨J,rfl⟩ := represent y
    simp only [last_K hr hb,hl.kk i j]
  · intro i j k y
    obtain ⟨J,rfl⟩ := represent y
    simp only [last_P hr hb,last_M hr hb]
    rw [hl.mp]
    split_ifs <;> simp only [map_add,map_sub,map_zero]
  · intro i j k y
    obtain ⟨J,rfl⟩ := represent y
    simp only [last_K hr hb,last_M hr hb]
    rw [hl.rotateK]
    split_ifs <;> simp only [map_add,map_sub,map_zero]
  intro i j y
  obtain ⟨J,rfl⟩ := represent y
  simp only [last_T hr hb,last_M hr hb,← map_sub,hl.bracket,map_neg]

theorem radial (ι : E →ₗᵢ[ℝ] H) : (action R ι).Radial (Jet.pairing (Limit R ι)) := by
  refine ⟨⟨fun _ _ => real_inner_comm ..,fun x hx => ?_⟩,?_⟩
  · change 0 < ⟪x,x⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  intro i x y
  obtain ⟨u,rfl⟩ := represent x
  obtain ⟨v,rfl⟩ := represent y
  rw [last_P hr hb,last_K hr hb]
  refine tendsto_nhds_unique (tendsto_pair ((channel R ι).P i u) v) ?_
  exact (tendsto_pair u ((channel R ι).K i v)).congr fun _ => (hb.adj _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray
end
