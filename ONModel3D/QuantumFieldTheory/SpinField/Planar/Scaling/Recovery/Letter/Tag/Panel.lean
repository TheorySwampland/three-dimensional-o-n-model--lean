module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Table

/-! Main and auxiliary windows are sampled in both colors.
The common denominator of the actual normalized update is
unchanged by a signed permutation of all input marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open Layer.Match
open UniqueCFT.Report (Law)

abbrev Slot (I J : Type) := Normalize.Slot (Option I × Fin 2) J

variable {I J A : Type} (w : Option I → Site → ℝ) (v : J → Site → ℝ)

def weights : Slot I J → Site → ℝ := Sum.elim (fun i => w i.1) (fun j => v j.1)

def color : Slot I J → Fin 2 := Sum.elim Prod.snd Prod.snd

def signed (j : Fin 2) (b : Bits) := sign (b j)

variable (m : ℕ) (z : ℝ) (g : Color)

def panel (y : Word Bits m) : Slot I J → ℝ :=
  Draw.signals m signed z (weights w v) color y

theorem reading_move (u : Site → ℝ) (j : Fin 2) (y : Word Bits m) :
    Draw.reading m signed z u j (fun i => g.bits (y i)) =
      g.value j (Draw.reading m signed z u (g.perm j) y) := by
  simp only [Draw.reading,Draw.sample,signed,Color.sign_bits,Color.value]
  cases g.negative j <;> simp [Finset.sum_neg_distrib]

theorem power_move [Fintype I] (y : Word Bits m) :
    Normalize.power (panel w v m z (fun i => g.bits (y i))) = Normalize.power (panel w v m z y) := by
  rw [Normalize.power,Normalize.power,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Normalize.main,panel,Draw.signals,weights,color,Sum.elim_inl,reading_move,Color.value_sq]
  exact Equiv.sum_comp g.perm (fun j => Draw.reading m signed z (w i) j y ^ 2)

theorem energy_move [Fintype J] (y : Word Bits m) :
    Normalize.energy (panel w v m z (fun i => g.bits (y i))) =
      Normalize.energy (panel w v m z y) := by
  unfold Normalize.energy
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [panel,Draw.signals,weights,color,Sum.elim_inr,reading_move,Color.value_sq]
  exact Equiv.sum_comp g.perm (fun j => Draw.reading m signed z (v i) j y ^ 2)

variable [Fintype I] [Fintype J] [Fintype A] (b : ℝ) (e : Gain) (t : ℝ)

theorem scale_move (y : Word Bits m) :
    Normalize.scale b (panel w v m z (fun i => g.bits (y i))) =
      Normalize.scale b (panel w v m z y) := by
  have h (u : Slot I J → ℝ) : Normalize.scale b u ^ 2 =
      b^2 + (b^2 * Normalize.power u + Normalize.energy u) := by
    simpa only [one_smul,one_pow,one_mul] using Normalize.scale_sq b 1 u
  have hp (u : Slot I J → ℝ) : 0 ≤ Normalize.scale b u := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ (hp _) (hp _)).mp ?_
  rw [h,h,power_move,energy_move]

def transmit (y : Word Bits m) :=
  e.law t (extra (Normalize.read b (panel w v m z y)))

theorem transmit_move (y : Word Bits m) :
    g.Carries (transmit w v m z b e t y)
      (transmit w v m z b e t (fun i => g.bits (y i))) := by
  have h : extra (Normalize.read b (panel w v m z (fun i => g.bits (y i)))) =
      g.act (extra (Normalize.read b (panel w v m z y))) := by
    funext j
    simp only [extra,Normalize.read,scale_move,Color.act,← Color.value_div]
    exact congrArg (· / _) (reading_move m z g (w none) j y)
  rw [transmit,transmit,h]
  exact g.carries_law _ _ _

def kernel (R : Vector I → Law A) :=
  Draw.step m (mark (A := A)) z (weights w v) color (Normalize.table J b (channel e R t))

theorem kernel_marginal (R : Vector I → Law A) (i : Site) (a : Word (A × Bits) m) :
    marginal (kernel w v m z b e t R i a) =
      transmit w v m z b e t (fun j => (a j).2) := by
  rw [kernel,Draw.step,Normalize.table,channel,marginal_response]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
