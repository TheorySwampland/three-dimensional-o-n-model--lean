module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Moment
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Expansion

/-! The signed marks give the difference of the two current products.
Marks on the same edge copy give the contact term. These are identities
of the spin readings before applying any upper bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open LeeYang
open LayerBridge.Capacity (mean_sub mean_add mean_const_mul)
open ExternalField.Decay (continuous_coord)
open Turn (contact current continuous_current continuous_contact)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ)

theorem contact_eq (e : E) :
    mean (A.action f) (contact A A.i A.j e) - mean (A.action f) (contact A A.k A.j e) =
      A.J e * pair A f (A.u e) (A.v e) := by
  rw [← mean_sub _ (continuous_contact A _ _ _) (continuous_contact A _ _ _)
    (Probe.continuous_action A f), pair, ← mean_const_mul]
  exact congrArg _ (funext fun _ => by simp only [contact]; ring)

def sample (d e : Arc E) (σ : V → Spin N) : ℝ :=
  A.J d.1 * A.J e.1 * (((σ (origin A d)).val A.i * (σ (dest A e)).val A.i -
    (σ (origin A d)).val A.k * (σ (dest A e)).val A.k) *
    ((σ (dest A d)).val A.j * (σ (origin A e)).val A.j))

omit [Fintype V] in
theorem continuous_sample (d e : Arc E) : Continuous (sample A d e) :=
  let h := fun x c => continuous_coord (N := N) (I := V) x c
  continuous_const.mul ((((h (origin A d) A.i).mul (h (dest A e) A.i)).sub
    ((h (origin A d) A.k).mul (h (dest A e) A.k))).mul
    ((h (dest A d) A.j).mul (h (origin A e) A.j)))

theorem separated_eq (d e : Arc E) : separated A f d e = mean (A.action f) (sample A d e) := by
  rw [separated, tag, ← mean_const_mul]
  rfl

def product (i : Fin N) (e d : E) (σ : V → Spin N) : ℝ :=
  current A i A.j e σ * current A i A.j d σ

omit [Fintype V] in
theorem continuous_product (i : Fin N) (e d : E) : Continuous (product A i e d) :=
  (continuous_current A _ _ _).mul (continuous_current A _ _ _)

theorem current_eq (e d : E) :
    mean (A.action f) (product A A.i e d) - mean (A.action f) (product A A.k e d) =
      (separated A f (e,true) (d,false) + separated A f (e,false) (d,true)) -
      (separated A f (e,true) (d,true) + separated A f (e,false) (d,false)) := by
  have hh := Probe.continuous_action A f
  have h := continuous_sample A
  simp only [separated_eq]
  rw [← mean_sub _ (continuous_product A _ e d) (continuous_product A _ e d) hh,
    ← mean_add _ (h _ _) (h _ _) hh, ← mean_add _ (h _ _) (h _ _) hh,
    ← mean_sub _ (F := fun σ => sample A (e,true) (d,false) σ + sample A (e,false) (d,true) σ)
      (G := fun σ => sample A (e,true) (d,true) σ + sample A (e,false) (d,false) σ)
      ((h _ _).add (h _ _)) ((h _ _).add (h _ _)) hh]
  refine congrArg (mean (A.action f)) (funext fun σ => ?_)
  simp [product, current, sample, origin, dest, Stiffness.Spectator.source, Stiffness.Spectator.target]
  ring

variable [DecidableEq E]

theorem angular_edge (e d : E) :
    combined A f e d true - combined A f e d false =
      (if e = d then mean (A.action f) (contact A A.i A.j e) -
        mean (A.action f) (contact A A.k A.j e) else 0) -
      (mean (A.action f) (product A A.i e d) - mean (A.action f) (product A A.k e d)) := by
  rw [combined_same, combined_opposite, contact_eq, current_eq]
  ring

theorem polar_eq (b c : E → ℝ) :
    Turn.polar A f b c = ∑ e, ∑ d, b e * c d *
      (combined A f e d true - combined A f e d false) := by
  rw [Turn.polar_eq, Turn.mixed, Turn.mixed]
  simp only [angular_edge, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold product
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
