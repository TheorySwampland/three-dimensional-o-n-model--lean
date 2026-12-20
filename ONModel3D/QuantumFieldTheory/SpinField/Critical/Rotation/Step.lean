module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.ChartTranslation

/-! Moving a midpoint across the reflected Gram pairing only requires
a joint translation and a permutation, applied to points and labels together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i : Fin 3}
  {h : Reflected M (coordinateFieldMirror i)} {k l : ℕ}
  {x : Config 2 k} {y : Config 2 l} {t : ℝ}

theorem Positive.head (hx : Positive i x) (ht : 0 < t) : Positive i (prepend i t x) := by
  have he : (fun j => prepend i t x j i) = Fin.cons (t/2) (fun j => x j i + t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j <;> simp [axis]
  constructor
  · intro j
    rw [congrFun he j]
    refine Fin.cases ?_ (fun a => ?_) j
    · simpa using half_pos ht
    · simpa using add_pos (hx.1 a) ht
  · rw [he,Fin.cons_injective_iff]
    refine ⟨?_,fun _ _ ha => hx.2 (add_right_cancel ha)⟩
    rintro ⟨a,ha⟩
    change x a i + t = t / 2 at ha
    linarith [hx.1 a]

theorem ChartDensity.reindex (hd : ChartDensity M K)
    (e : Fin l ≃ Fin k) (a : Fin k → Fin N) (hx : x ∈ chart k) :
    K l (a ∘ e) (x ∘ e) = K k a x := by
  have hkl : l = k := by simpa using Fintype.card_congr e
  subst l
  exact hd.permutation k a e x hx

/-- The leftmost symbol of the left block becomes the first symbol of
the right block. -/
def transfer (k l : ℕ) : Fin (k+(l+1)) ≃ Fin ((k+1)+l) where
  toFun := Fin.addCases (fun a => Fin.castAdd l a.succ)
    (Fin.cases (Fin.castAdd l 0) (Fin.natAdd (k+1)))
  invFun := Fin.addCases (Fin.cases (Fin.natAdd k 0) (Fin.castAdd (l+1)))
    (fun a => Fin.natAdd k a.succ)
  left_inv a := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp
    · refine Fin.cases ?_ (fun b => ?_) j <;> simp
  right_inv a := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · refine Fin.cases ?_ (fun b => ?_) j <;> simp
    · simp

theorem transfer_labels (a : Fin k → Fin N) (b : Fin l → Fin N) (j : Fin N) :
    (Fin.append (Fin.cons j a) b) ∘ transfer k l = Fin.append a (Fin.cons j b) := by
  funext s
  refine Fin.addCases (fun r => ?_) (fun r => ?_) s
  · simp [transfer]
  · refine Fin.cases ?_ (fun u => ?_) r <;> simp [transfer]

theorem transfer_points (x : Config 2 k) (y : Config 2 l) (i : Fin 3) (t : ℝ) :
    (fun a => mirrorPair i (prepend i t x) y a + t • axis i) ∘ transfer k l =
      mirrorPair i x (prepend i t y) := by
  funext s
  refine Fin.addCases (fun r => ?_) (fun r => ?_) s
  · simp [transfer,mirrorPair,(axis_forward i).reflected]
  · refine Fin.cases ?_ (fun u => ?_) r
    · simp [transfer,mirrorPair,(axis_forward i).reflected]
      module
    · simp [transfer,mirrorPair]

theorem PointFamily.symmetric (V : PointFamily h K) (hd : ChartDensity M K)
    (a : Fin k → Fin N) (b : Fin l → Fin N) (j : Fin N)
    (ht : 0 < t) (hx : Positive i x) (hy : Positive i y) :
    ⟪V.vector (k+1) (Fin.cons j a) (prepend i t x),V.vector l b y⟫_ℂ =
      ⟪V.vector k a x,V.vector (l+1) (Fin.cons j b) (prepend i t y)⟫_ℂ := by
  rw [V.gram _ _ (hx.head ht) hy,V.gram _ _ hx (hy.head ht)]
  have hu := (hx.head ht).pair hy
  have he := hd.reindex (transfer k l) (Fin.append (Fin.cons j a) b)
    (Vacuum.chart_add (t • axis i) hu)
  rw [transfer_labels,transfer_points,Vacuum.chart_translate hd h.invariant _ _ hu] at he
  exact congrArg Complex.ofReal he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
