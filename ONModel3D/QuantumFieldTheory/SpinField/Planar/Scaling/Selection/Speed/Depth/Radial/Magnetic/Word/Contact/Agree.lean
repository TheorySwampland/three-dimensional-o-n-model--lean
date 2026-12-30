module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Stationary

/-! Pass from uniform scalar substitution on the active labels to
agreement in the original norm. Only the endpoint reserve changes
when the comparison is made with another trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Asymptotics Finset Meet Meet.Weight
open Selection.Path Selection.Path.Move Selection.Path.Series
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {a : ℕ → ℝ} {y : ℕ → X} {Z z : ℕ → V}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X V}
    {S : Space Ω V ℝ} {B D m R : ℕ}
    {p : ℕ → FormalMultilinearSeries ℝ X V}
    {A : ℕ → ℝ} {N : ℕ → ℕ}

theorem Single.agree (h : Single l y a Z S v) (ha : PositiveScale l a)
    (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s) (hr : Room l a A N)
    (hp : Data l S A N p z v) (hz : Decay l S Z) :
    Agree l a (values p (fun _ => y)) (fun _ => Z) := by
  have he : Data l S A N p Z v := ⟨hz,hp.level,hp.rough⟩
  have hd := (he.estimate ha hr).depth_bounds ha
  have hb : y =O[l] a := IsBigO.of_norm_eventuallyLE hy
  have ht := hb.trans_tendsto ha.zero
  intro k
  have hext : ∀ᶠ C in atTop, ∀ i ∈ range (k+1),
      (fun n => restrict (S.cut a C) p n i - p n i) =O[l] fun n => a n ^ k :=
    (eventually_all_finset _).mpr fun i _ => hd.exterior i k
  obtain ⟨C,hz,hc⟩ := ((hd.stationary k).and hext).exists
  obtain ⟨j,hj,hin⟩ := hd.interior (h.substitution ha) ht
    (hy.and (ha.zero.eventually_le_const zero_lt_one)) C k k
  have h₁ := apply_bound (hd.continuous C)
    (Move.lower hd.bounded hb ha.zero hj (Nat.le_succ k))
  simp only [one_mul,map_sub] at h₁
  have h₂ := jet_of_coeff (p := restrict (S.cut a C) p) (q := p) ht hc
  have h₃ : (fun n => jet p k y n - Z n) =O[l] fun n => a n ^ k := by
    refine (((hin.sub h₁).add hz).sub h₂).congr_left fun n => ?_
    rw [sub_sub_sub_cancel_left,sub_add_sub_cancel,jet_restrict,sub_sub_sub_cancel_left]
  filter_upwards [eventually_ge_atTop k] with m hm
  exact ((Move.lower hd.bounded hb ha.zero hm (Nat.le_succ k)).add h₃).congr_left
    fun _ => sub_add_sub_cancel _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
