module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Path

/-! Postprocessing is a single positive linear map on all actual cylinder series, even when the two readings use different windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density)
open Magnetic.Word.Track (report Sides)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T : Finset Site} {a : Cell} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}

open PowerSeries WordJet
open Magnetic.Word.Trace (Post Near Path Support)
open Magnetic.Word.Profile (test unitSeries base)
open Magnetic.Word.Latent (Consistent)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}

def evaluate (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ) (x : X)
    (F : Kernel (↥S → A) I) (a : I) := test U s i (fun y => F.mass y a) x

theorem evaluate_eq (k : ℕ) {a₀ : I} :
    coeff k (evaluate U s i x F a₀) = ∑ y, F.mass y a₀ * U i S y s k (fun _ => x) := by
  simp only [evaluate,test,map_sum,coeff_C_mul,Profile.ray,coeff_mk]

theorem post [Nonempty A] (hu : Consistent U) (h : Post G F) :
    ∃ L : Kernel J I, ∀ s i (x : X) a, evaluate U s i x F a =
      ∑ b, C (L.mass b a) * evaluate U s i x G b := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L,?_⟩
  intro s i x a
  ext k
  let V := S ∪ T
  have hs : S ⊆ V := subset_union_left
  have ht : T ⊆ V := subset_union_right
  have he (y : ↥V → A) : F.mass (project hs y) a =
      ∑ b, G.mass (project ht y) b * L.mass b a := by
    let z : Site → A := fun v => if h : v ∈ V then y ⟨v,h⟩ else Classical.arbitrary A
    have h₁ : project hs y = fun v => z v.val := by
      funext v
      rw [show z v.val = _ from dite_eq_left (hs v.property)]
      rfl
    have h₂ : project ht y = fun v => z v.val := by
      funext v
      rw [show z v.val = _ from dite_eq_left (ht v.property)]
      rfl
    rw [h₁,h₂,hL]
  simp only [map_sum,coeff_C_mul,evaluate_eq]
  rw [hu s i k x hs (fun y => F.mass y a)]
  simp_rw [fun b => hu s i k x ht (fun y => G.mass y b),he,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
