module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Slice

/-! The ordered kernel has a single free insertion. Its spectator readings are defined through the arbitrary-degree exterior chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

def kernel (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ)
    (V : Family (Space G Δ)) : ScalarStressKernel 2 (Fin 2)
  | 0, _, _ => 0
  | m+1, l, y => match l 0 with
    | .inl _ => 0
    | .inr A => if ∀ i : Fin m, (l i.succ).isLeft then
        read G Δ d ((Sum.elim id fun _ => 0) ∘ Fin.tail l) (y 0) (Fin.tail y)
          (polarize V A) else 0

theorem kernel_head (V : Family (Space G Δ)) (A : Tensor)
    (l : Fin n → Fin 2) (p : Config 2 (n+1)) :
    kernel G Δ d V (n+1) (Fin.cons (.inr A) (.inl ∘ l)) p =
      read G Δ d l (p 0) (Fin.tail p) (polarize V A) := by
  simp [kernel,Function.comp_def]

theorem kernel_cons (V : Family (Space G Δ)) (A : Tensor) (l : Fin n → Fin 2)
    (x : Point 2) (y : Config 2 n) :
    kernel G Δ d V (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y) =
      read G Δ d l x y (polarize V A) := by
  rw [kernel_head, Fin.cons_zero, Fin.tail_cons]

theorem kernel_single (V : Family (Space G Δ)) (a b : Fin 3) (l : Fin n → Fin 2)
    (x : Point 2) (y : Config 2 n) :
    kernel G Δ d V (n+1) (Fin.cons (.inr (Matrix.single a b 1)) (.inl ∘ l))
      (Fin.cons x y) = read G Δ d l x y (V a b) := by
  rw [kernel_cons,polarize_single]

theorem kernel_tail (V : Family (Space G Δ)) {l : Fin (n+1) → Fin 2 ⊕ Tensor}
    {i : Fin n} {A : Tensor} (hl : l i.succ = .inr A) (p : Config 2 (n+1)) :
    kernel G Δ d V (n+1) l p = 0 := by
  have h : ¬∀ j : Fin n, (l j.succ).isLeft := fun hf => by simpa [hl] using hf i
  rw [kernel]
  cases l 0 <;> simp [h]


theorem kernel_entry (V : Family (Space G Δ)) (l : Fin n → Fin 2)
    (y : Config 2 n) (a b : Fin 3) (x : Point 2) :
    entry (kernel G Δ d V) l y a b x = read G Δ d l x y (V a b) :=
  kernel_single V a b l x y

theorem Slice.polarized (h : Slice G Δ d V) (A : Tensor) : Eigen G Δ d (polarize V A) := by
  intro t ht
  simp only [polarize,map_sum,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h.mode i j t ht,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
