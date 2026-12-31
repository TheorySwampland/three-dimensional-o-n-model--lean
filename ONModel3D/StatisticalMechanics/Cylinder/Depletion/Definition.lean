module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Source
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Clipped

/-! Local tests for the field path. Both endpoints and the finite
free correlation are clipped before taking logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open Stiffness PhaseDiagram

def clip (t a : ℝ) := -Real.log (max a (Real.exp (-t)))

def price (β t : ℝ) (n : ℕ) (a : Site → ℝ) (x y : Site) :=
  Stem.clipped β t (box (5*n)) a x y + clip t (a x) + clip t (a y)

def bill (β t : ℝ) (n d : ℕ) (k : Fin 3) (a : Site → ℝ) :=
  ∑ x ∈ box (3*n), price β t n a x (x + Pi.single k (d:ℤ))

def read {I : Type} [AddCommGroup I] (p : Site →+ I) (i : I) (a : I → ℝ) (x : Site) :=
  a (i + p x)

theorem continuous_clip (t : ℝ) : Continuous (clip t) :=
  ((continuous_id.max continuous_const).log fun _ => (lt_max_of_lt_right (Real.exp_pos _)).ne').neg

theorem continuous_price (β t : ℝ) (n : ℕ) (x y : Site) :
    Continuous fun a => price β t n a x y :=
  ((Stem.continuous_clipped β t _ x y).add ((continuous_clip t).comp (continuous_apply x))).add
    ((continuous_clip t).comp (continuous_apply y))

theorem continuous_bill (β t : ℝ) (n d : ℕ) (k : Fin 3) :
    Continuous (bill β t n d k) :=
  continuous_finsetSum _ fun _ _ => continuous_price _ _ _ _ _

theorem continuous_read {I : Type} [AddCommGroup I] (p : Site →+ I) (i : I) :
    Continuous (read p i) :=
  continuous_pi fun _ => continuous_apply _

theorem end_mem {n d : ℕ} (hd : d ≤ n) (k : Fin 3) {x : Site} (hx : x ∈ box (3*n)) :
    x ∈ box (5*n) ∧ x + Pi.single k (d:ℤ) ∈ box (5*n) := by
  rw [Pressure.box_mem_iff] at hx
  constructor <;> rw [Pressure.box_mem_iff] <;> intro j
  · have h := hx j
    push_cast at *
    omega
  · have h := hx j
    rw [Pi.add_apply]
    rw [Pi.single_apply]
    split <;>
      push_cast at * <;> omega

theorem freeBox_congr {Λ : Finset Site} {a b : Site → ℝ} (h : ∀ z ∈ Λ, a z = b z)
    (β : ℝ) (x y : Site) : Stem.freeBox β Λ a x y = Stem.freeBox β Λ b x y := by
  have he : Local.pairs Λ (Frozen.bond β a) = Local.pairs Λ (Frozen.bond β b) := by
    funext i j
    refine Finset.sum_congr rfl fun e _ => ?_
    split
    next hp => rw [Frozen.bond,Frozen.bond,h e.1 (hp.1.symm ▸ i.property),
      h (target e) (hp.2.symm ▸ j.property)]
    rfl
  simp only [Stem.freeBox,he]

theorem bill_congr {n d : ℕ} (hd : d ≤ n) {a b : Site → ℝ}
    (h : ∀ z ∈ box (5*n), a z = b z) (β t : ℝ) (k : Fin 3) :
    bill β t n d k a = bill β t n d k b := by
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx',hy⟩ := end_mem hd k hx
  rw [price,price,Stem.clipped,Stem.clipped,freeBox_congr h,h _ hx',h _ hy]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
end
