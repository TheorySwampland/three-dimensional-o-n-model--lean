module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Continuous

/-! The two-point function of two residues is continuous in the second point at a displacement
along a coordinate axis, uniformly at large radii, decay-vanish.md, 四.10. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε : ℝ} {p q : Space} {L : ℕ}

theorem taken_continuous (hb : Bounded i j ν) (h : Threshold.BoundaryState β ν) (hε : 0 < ε)
    {a : Fin 3} (hpq : IsImage a p q) (ht : 64 * ε ≤ |q a - p a|) (hp : ‖p‖ + 2 * ε < L)
    (hq : ‖q‖ + 2 * ε < L) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ R : ℕ in atTop, ∀ q' : Space, ‖q' - q‖ ≤ κ →
      |read i j ν (taken true L ε p ++ taken false L ε q') R -
        read i j ν (taken true L ε p ++ taken false L ε q) R| ≤ η := by
  have hL : 1 ≤ L := by
    have : (0:ℝ) < L := by linarith [norm_nonneg p]
    exact_mod_cast this
  obtain ⟨K,hK,h1⟩ := ring_shell hε L
  let D := 2 * (‖p‖ + ‖q‖) + 2 * ε
  have hD : 0 ≤ D := by positivity
  have hne : p a ≠ q a := fun e => by
    rw [e,sub_self,abs_zero] at ht
    linarith
  have hD1 (l : Fin 3) : |p l| ≤ D / 2 :=
    (Tensor.abs_apply_le p l).trans (by simp only [D]; linarith [norm_nonneg q])
  have hD2 (l : Fin 3) : |q l| ≤ D / 2 :=
    (Tensor.abs_apply_le q l).trans (by simp only [D]; linarith [norm_nonneg p])
  obtain ⟨M,R₀,hM,h2⟩ := word_continuous hb h 2 (by positivity : 0 < ε / 8) hD K hpq hne hD1 hD2
  let κ := min (|q a - p a| / 256) (min (η / (8 * M)) ((L - (‖q‖ + 2 * ε)) / 2))
  have ht0 : 0 < |q a - p a| := by linarith
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  refine ⟨κ,hκ,?_⟩
  filter_upwards [carried_word hb hε hL (max ‖p‖ (‖q‖ + κ)) (half_pos hη),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 / ε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / κ),eventually_ge_atTop R₀,
    eventually_ge_atTop 1] with R h3 h16 hκR hR0 hR q' hq'
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hκ1 : κ ≤ |q a - p a| / 256 := min_le_left _ _
  have hκ2 : κ ≤ η / (8 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ (L - (‖q‖ + 2 * ε)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hq1 : ‖q'‖ ≤ ‖q‖ + κ := by linarith [norm_le_norm_sub_add q' q]
  have hd1 : |q a - p a| ≤ ‖p - q‖ := by
    have := Tensor.abs_apply_le (p - q) a
    rwa [PiLp.sub_apply,abs_sub_comm] at this
  have hd2 : 6 * ε ≤ ‖p - q'‖ := by
    have h5 := norm_sub_le_norm_sub_add_norm_sub p q' q
    linarith
  have hsp := spread_two (D := ‖p‖ + ‖q‖) hε hR h16 (by linarith [norm_nonneg q])
    (by linarith [norm_nonneg p]) (by linarith : 6 * ε ≤ ‖p - q‖) (h1 R false p hR hL)
    (dot_pole hK hR true p) (h1 R true q hR hL) (dot_pole hK hR false q)
  have hsp' := Spread.mono hsp le_rfl (show ‖p‖ + ‖q‖ + 2 * ε ≤ D by
    simp only [D]
    linarith [norm_nonneg p,norm_nonneg q])
  have hV : Spread (ε / 8) D K R (residueWord L ε p R) :=
    hsp'.sublist (List.sublist_append_left (residueWord L ε p R) (coWord L ε q R))
  have hW : Spread (ε / 8) D K R (coWord L ε q R) :=
    hsp'.sublist (List.sublist_append_right (residueWord L ε p R) (coWord L ε q R))
  have h4 := h2 R hR0 (residueWord L ε p R) (coWord L ε q R) (offset R q q') (2 * κ) (by simp [residueWord])
    (by simp [coWord]) hV hW ((close_pair hε h16 hR p L false true).mono (by linarith))
    ((close_pair hε h16 hR q L true false).mono (by linarith)) (by positivity) (by linarith) (fun l => by
      have h5 := offset_apply R hR q q' l
      have h6 := (Tensor.abs_apply_le (q' - q) l).trans hq'
      rw [PiLp.sub_apply] at h6
      have h7 : 4 ≤ κ * R := by
        rwa [div_le_iff₀' hκ] at hκR
      have h8 := abs_sub_abs_le_abs_sub (offset R q q' l : ℝ) (R * (q' l - q l))
      rw [abs_mul,Nat.abs_cast] at h8
      have h9 : (R:ℝ) * |q' l - q l| ≤ R * κ := by gcongr
      linarith)
  rw [coWord_push] at h4
  have h5 := h3 q q' p (shiftPerm (offset R q q')) true (residueWord L ε p R) [.pole false (corner R q')]
    (.pole false (corner R q')) (.wave false (shell L ε p R)) (.pole true (corner R p)) hq
    (by linarith) (hq1.trans (le_max_right _ _)) (le_max_left _ _) hd2 (shift_carries hR q q')
    ⟨false,.inl rfl⟩ ⟨true,.inl rfl⟩ ⟨false,rfl⟩ (List.Sublist.refl _) (List.Sublist.refl _)
  have h6 : M * (2 * κ) ≤ η / 4 := by
    calc _ ≤ M * (2 * (η / (8 * M))) := by gcongr
      _ = _ := by field_simp; norm_num
  change |mean i j ν R (residueWord L ε p R ++ coWord L ε q' R) -
    mean i j ν R (residueWord L ε p R ++ coWord L ε q R)| ≤ η
  rw [abs_sub_comm] at h5
  exact (abs_sub_le _ _ _).trans ((add_le_add h5 (h4.trans h6)).trans (by linarith))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
