module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Split.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Face
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit

/-! Cost of the two independent copies of one face. The site term uses
only the loss of one copy, while each edge pairs the loss of one copy
with the interior two-point function of the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Split

open NonGaussian Bridge Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.Directional (adjacent)

variable {ν : State} {R l : ℕ} {C D : ℝ}

def site (ν : State) (R l : ℕ) (D : ℝ) (e : Side) (y : Site) : ℝ :=
  if l < depth R e y then D * visit ν R y else 0

def edge (ν : State) (R l : ℕ) (C : ℝ) (e : Side) (y : Site) : ℝ :=
  if depth R e y ≤ l then C * twoPoint ν (sink R - y) else 0

def fee (R : ℕ) (f w A X B Y : Site → ℝ) : ℝ :=
  ((∑ y ∈ box R, f y * A y) + (∑ y ∈ box R, f y * B y)) +
    ∑ x ∈ box R, ∑ y ∈ adjacent x, (w y * X x * B y + w y * A y * Y x)

def cost (ν : State) (R l : ℕ) (C D : ℝ) (e : Side) (t u : Site → ℝ) : ℝ :=
  fee R (site ν R l D e) (edge ν R l C e)
    (fun y => 1 - t y) (inside R t) (fun y => 1 - u y) (inside R u)

private theorem swap (R : ℕ) (f w A X B Y : Site → ℝ) :
    fee R f w A X B Y = fee R f w B Y A X := by
  rw [fee, fee, add_comm (∑ y ∈ box R, f y * A y)]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem replace (hf : FaceBound ν) (e : Side) (f w A X : Site → ℝ)
    (hf₀ : ∀ y ∈ box R, 0 ≤ f y) (hw : ∀ y, 0 ≤ w y) (ha : ∀ y, 0 ≤ A y)
    (hx : ∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ X x) {d : ℝ}
    (hd : ∀ u, Admissible R e u → d ≤ fee R f w A X (fun y => 1 - u y) (inside R u)) :
    d ≤ fee R f w A X (fun y => twoPoint ν (mirror R e y - y))
      (fun x => twoPoint ν x - twoPoint ν (mirror R e x)) := by
  rw [fee, add_assoc, ← sub_le_iff_le_add']
  refine weighted hf R e f (fun x y => w y * X x) (fun _ y => w y * A y) hf₀
    (fun x hx' y hy => mul_nonneg (hw y) (hx x hx' y hy))
    (fun _ _ y _ => mul_nonneg (hw y) (ha y)) _ ?_
  intro u h₀ h₁ h₂
  rw [sub_le_iff_le_add', ← add_assoc]
  exact hd u ⟨h₀,h₁,h₂⟩

/-- Integrating one copy at a time preserves both kinds of cost. -/
theorem two_copy (hν : IsFreeBoundaryState betaChi ν) (hf : FaceBound ν)
    (hC : 0 < C) (hD : 0 < D) (e : Side) {d : ℝ}
    (hd : ∀ t u, Admissible R e t → Admissible R e u → d ≤ cost ν R l C D e t u) :
    d ≤ 2*C * shallow ν R l e + 2*D * deep ν R l e := by
  let f := site ν R l D e
  let w := edge ν R l C e
  let G (y : Site) := twoPoint ν (mirror R e y - y)
  let X (x : Site) := twoPoint ν x - twoPoint ν (mirror R e x)
  have hf₀ (y : Site) (_ : y ∈ box R) : 0 ≤ f y := by
    have hv : 0 ≤ visit ν R y := by
      rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
      exact fourPoint_nonneg Threshold.betaChi_pos.le _ _ _ _
    exact ite_nonneg (mul_nonneg hD.le hv) le_rfl
  have hw (y : Site) : 0 ≤ w y :=
    ite_nonneg (mul_nonneg hC.le (Threshold.twoPoint_nonneg hν _)) le_rfl
  have h : d ≤ fee R f w G X G X := by
    refine replace hf e f w G X hf₀ hw (fun _ => Threshold.twoPoint_nonneg hν _)
      (diff_nonneg hf e) ?_
    intro t ht
    rw [swap]
    exact replace hf e f w _ _ hf₀ hw (fun y => sub_nonneg.mpr (ht.2.1 y))
      (fun _ _ _ _ => inside_nonneg _ _ _) (fun u hu => hd t u ht hu)
  refine h.trans_eq ?_
  rw [fee, ← two_mul, add_comm, shallow, deep]
  apply congrArg₂ (· + ·)
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [w, edge, G, X]
    split <;> ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [f, site, G]
    split <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Split
end
