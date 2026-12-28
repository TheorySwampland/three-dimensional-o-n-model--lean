module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Contraction

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

namespace Compressed

/-! Successive changes of the origin and radius for a reflected point
word. The action is only composed when the intermediate word stays
strictly inside the punctured ball. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r s t : ℝ} {u v : Point 2}


def inverseShift (w : Word) (v : Point 2) : Config 2 w.length :=
  fun j => inversion (w.outer j - v)

def weight (Δ : ℝ) (w : Word) (r : ℝ) (v : Point 2) : ℝ :=
  energy Δ w.length r * (size Δ (inverseShift w v) / w.scale Δ)

def act (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (w : Word)
    (a : ℝ × Point 2) : Space G Δ :=
  weight Δ w a.1 a.2 • state G Δ w.label (a.1 • inverseShift w a.2)

@[simp] theorem inverseShift_zero (w : Word) : inverseShift w 0 = w.point := by
  funext i
  simp [inverseShift,Word.outer,inv_twice]

@[simp] theorem weight_zero (Δ : ℝ) (w : Word) (r : ℝ) :
    weight Δ w r 0 = energy Δ w.length r := by
  rw [weight,inverseShift_zero,show size Δ w.point = w.scale Δ from rfl,
    div_self (w.scale_pos Δ).ne',mul_one]

@[simp] theorem act_zero (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (w : Word) (r : ℝ) :
    act G Δ w (r,0) = orbit G Δ r w := by
  rw [act]
  simp only [weight_zero,inverseShift_zero]
  rfl

theorem act_half (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (w : Word) (u : Point 2) :
    act G Δ w (1/2,u) = moved G Δ u w := by
  have hs : shift u w = (1/2:ℝ) • inverseShift w u := by
    funext i
    simp only [shift,Function.comp_apply,Pi.smul_apply,inverseShift,
      inv_scale (by norm_num : (0:ℝ) < 2),one_div]
  have he := energy_mul Δ w.length (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) < 1/2)
  rw [show (2:ℝ) * (1/2) = 1 by norm_num,energy_one] at he
  rw [moved,hs,size_scale Δ (by norm_num : (0:ℝ) < 1/2),act,weight]
  congr 1
  dsimp only
  calc
    _ = (energy Δ w.length 2 * energy Δ w.length (1/2)) *
      (energy Δ w.length (1/2) * (size Δ (inverseShift w u) / w.scale Δ)) := by
        rw [← he,one_mul]
    _ = _ := by ring

variable {w : Word}

def atWord (h : Good (r • inverseShift w u)) : Word := h.word w.label

theorem nested (hr : 0 < r) (h : Good (r • inverseShift w u)) (v : Point 2) :
    inverseShift (atWord h) v = r • inverseShift w (u + r • v) := by
  funext i
  change inversion (inversion (r • inversion (w.outer i - u)) - v) =
    r • inversion (w.outer i - (u + r • v))
  have he : r⁻¹ • (w.outer i - u) - v =
      r⁻¹ • (w.outer i - (u + r • v)) := by
    rw [← sub_sub,smul_sub _ _ (r • v),inv_smul_smul₀ hr.ne']
  rw [inv_scale hr,inv_twice,he,inv_scale (inv_pos.mpr hr),inv_inv]

theorem weight_mul (Δ : ℝ) (hr : 0 < r) (h : Good (r • inverseShift w u))
    (hs : 0 < s) (v : Point 2) :
    weight Δ w r u * weight Δ (atWord h) s v =
      weight Δ w (r*s) (u+r • v) := by
  have hs₀ : (atWord h).scale Δ = energy Δ w.length r ^ 2 * size Δ (inverseShift w u) :=
    size_scale Δ hr _
  have hp := size_pos Δ h
  rw [size_scale Δ hr] at hp
  have hu := (pos_of_mul_pos_right hp (sq_nonneg _)).ne'
  have hr₀ := (energy_pos Δ w.length hr).ne'
  rw [weight,weight,weight,nested hr h,hs₀,energy_mul Δ _ hr hs]
  erw [size_scale Δ hr (inverseShift w (u + r • v))]
  dsimp only [atWord,Good.word]
  field_simp

theorem act_mul (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (hr : 0 < r) (h : Good (r • inverseShift w u)) (hs : 0 < s) (v : Point 2) :
    weight Δ w r u • act G Δ (atWord h) (s,v) =
      act G Δ w (r*s,u+r • v) := by
  rw [act,act,smul_smul]
  dsimp only
  rw [weight_mul Δ hr h hs,nested hr h]
  dsimp only [atWord,Good.word]
  erw [smul_smul s r (inverseShift w (u + r • v)),mul_comm s r]

end Compressed

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
