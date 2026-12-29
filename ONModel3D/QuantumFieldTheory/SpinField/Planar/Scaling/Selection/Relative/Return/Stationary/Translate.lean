module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance

/-! The actual one-letter conditional kernel is covariant under
translations. The translated touching weight and ordinary deletion
intertwine its coefficientwise normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Restart.Layer
open MeasureTheory Packet.Field Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

section Weight

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (hh : Homogeneous q)

theorem shift_times (u : Site) (f g : regular hk) :
    shiftMap hk hh u (times f g) = times (shiftMap hk hh u f) (shiftMap hk hh u g) := by
  apply Subtype.ext
  simp only [shiftMap_apply]
  apply Lp.ext
  have h := (shift_preserves hh u).quasiMeasurePreserving.ae_eq_comp (times_ae f g)
  filter_upwards [translate_ae hh u (times f g).val,h,
    times_ae (shiftMap hk hh u f) (shiftMap hk hh u g),
    translate_ae hh u f.val,translate_ae hh u g.val] with x h₀ h₁ h₂ h₃ h₄
  rw [h₀,h₁,h₂]
  change f.val (Reference.shift u x) * g.val (Reference.shift u x) =
    Meet.Restart.Layer.translate hh u f.val x * Meet.Restart.Layer.translate hh u g.val x
  rw [h₃,h₄]
  rfl

theorem shift_eliminate (e : Estimates hk) (u i : Site) (f : regular hk) :
    eliminate e (u+i) (shiftMap hk hh u f) = shiftMap hk hh u (eliminate e i f) :=
  Subtype.ext (translate_condition hk hh u i f.val)

theorem touch_translate (u i : Site) (f : regular hk) :
    touch hk hh (u+i) f = shiftMap hk hh u (touch hk hh i f) := by
  apply Subtype.ext
  rw [shiftMap_apply]
  change (∑' r, contribution hk (StatisticalMechanics.move (u+i) (box r)) r f) =
    translate hh u (∑' r, contribution hk (StatisticalMechanics.move i (box r)) r f)
  rw [ContinuousLinearMap.map_tsum _ (norm_summable hk hh i f).of_norm]
  refine tsum_congr fun r => ?_
  simp only [contribution,StatisticalMechanics.move,sum_map,map_sum]
  refine sum_congr rfl fun x _ => ?_
  change atom hk r ((u+i)+x) f.val = translate hh u (atom hk r (i+x) f.val)
  rw [← translate_atom hk hh r ((u+i)+x),← translate_atom hk hh r (i+x),add_assoc,
    Meet.Restart.Layer.translate_add,ContinuousLinearMap.comp_apply]

variable (e : Estimates hk) (h : Series ι (regular hk)) (h0 : term 0 h = 0)

theorem weight_root_translate (u i : Site) (d : ι →₀ ℕ) :
    (weight_root e h h0 hh (u+i)).entry d =
      shiftMap hk hh u ((weight_root e h h0 hh i).entry d) := by
  let T := shiftMap hk hh u
  let H (b : Bool) (k : ι →₀ ℕ) := touch hk hh (if b then u+i else i) (term k h)
  have H0 (b : Bool) : H b 0 = 0 := by simp only [H,h0,touch_zero]
  let P (_ : ι →₀ ℕ) (f : Bool → regular hk) := f true = T (f false)
  have hP : ∀ k, P k (fun b => (boltzmann e (H b) (H0 b)).entry k) := by
    apply boltzmann_induction e H H0 P
    · exact (shift_unit hh e u).symm
    · intro k
      exact (map_zero T).symm
    · intro k f g hf hg
      change f true + g true = T (f false + g false)
      rw [map_add,← hf,← hg]
    · intro a b f g hf hg
      change times (f true) (g true) = T (times (f false) (g false))
      rw [hf,hg,shift_times hh]
    · intro k c g hg
      change c • g true = T (c • g false)
      rw [map_smul,hg]
    · intro k
      exact touch_translate hh u i (term k h)
  exact hP d

theorem root_gamma_translate (u i : Site) (d : ι →₀ ℕ) (f : regular hk) :
    (weight_root e h h0 hh (u+i)).gamma (u+i) d (shiftMap hk hh u f) =
      shiftMap hk hh u ((weight_root e h h0 hh i).gamma i d f) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    rw [Density.recursion,Density.recursion,map_sub,map_sum,weight_root_translate hh e h h0,
      ← shift_times hh,shift_eliminate hh]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨hne,hm⟩ := mem_erase.mp ha
    have ht : a.2 < d := lt_of_le_of_ne (le_add_self.trans_eq (mem_antidiagonal.mp hm))
      (fun he => hne (Prod.ext (by simpa [he] using mem_antidiagonal.mp hm) he))
    rw [weight_root_translate hh e h h0,ih a.2 ht,← shift_times hh,shift_eliminate hh]

end Weight

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

theorem packet_gamma_translate (u i : Site) (d : Fin r →₀ ℕ) (x : regular v.fixed) :
    let g := fun j => (weight_root v.estimates s.dynamics.potential
      s.dynamics.initial v.homogeneous j).gamma j
    g (u+i) d (shiftMap v.fixed v.homogeneous u x) =
      shiftMap v.fixed v.homogeneous u (g i d x) :=
  root_gamma_translate v.homogeneous v.estimates s.dynamics.potential s.dynamics.initial u i d x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
