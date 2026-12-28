module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Lie
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Transport

/-! The reflected stress columns are divergence free throughout the transition
shell. Pairings against arbitrary radial vectors are continuous there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {u : Point 2}

def observed (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (b : Fin 3) (v : Space G Δ) : Column :=
  fun a u => ⟪jointState hg i (Matrix.single a b 1) u, v⟫_ℝ

def physical (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i : Fin 2) (l : Fin n → Fin 2) (x : Config 2 n) (b : Fin 3) : Column :=
  fun a u => correlator G Δ i l (Matrix.single a b 1) u x

theorem observed_admissible (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (b : Fin 3) (v : Space G Δ) : Admissible (observed hg i b v) := by
  intro a z hz
  exact (jointState_continuous hg i _ (transition_inside hz).1
    (transition_inside hz).2).inner continuousAt_const

theorem flux_observed (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (b : Fin 3) (v : Space G Δ) :
    flux (observed hg i b v) = ⟪chargeState hg i b, v⟫_ℝ :=
  (chargeState_inner hg i b v).symm

theorem observed_state (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (l : Fin n → Fin 2) (hx : Good x) (b a : Fin 3)
    (hu : u ∈ transition) :
    observed hg i b (state G Δ l x) a u = physical G Δ i l x b a u :=
  jointState_inner hg i l _ (transition_inside hu).1 (transition_inside hu).2 hx

theorem flux_physical (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3) :
    flux (physical G Δ i l x b) = ⟪chargeState hg i b, state G Δ l x⟫_ℝ :=
  (flux_congr (fun a _ hu => (observed_state hg i l hx b a hu).symm)).trans
    (flux_observed hg i b _)

theorem physical_eq (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i : Fin 2) (l : Fin n → Fin 2) (x : Config 2 n) (b a : Fin 3) :
    physical G Δ i l x b a = fun u => radialFactor Δ x *
      entry G (Fin.cons i l) (Fin.cons 0 (inversion ∘ x)) a b u := by
  funext z
  simp only [physical, correlator, entry, Fin.comp_cons]

theorem physical_regular (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3) :
    RegularColumn (physical G Δ i l x b) := by
  intro a z hz
  rw [physical_eq]
  exact contDiffAt_const.mul (entry_smooth hg _ (double_distinct (transition_inside hz).1
    (transition_inside hz).2 hx) a b)

theorem physical_closed (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3) :
    ClosedColumn (physical G Δ i l x b) := by
  intro z hz
  have hd := double_distinct (transition_inside hz).1 (transition_inside hz).2 hx
  have he (a : Fin 3) :
      fderiv ℝ (physical G Δ i l x b a) z (axis a) =
        radialFactor Δ x * fderiv ℝ (entry G (Fin.cons i l)
          (Fin.cons 0 (inversion ∘ x)) a b) z (axis a) := by
    rw [physical_eq]
    have h := (entry_smooth hg (Fin.cons i l) hd a b).differentiableAt (by simp)
    rw [(h.hasFDerivAt.const_mul (radialFactor Δ x)).fderiv]
    rfl
  simp only [he, ← Finset.mul_sum]
  rw [show (∑ a, fderiv ℝ (entry G (Fin.cons i l) (Fin.cons 0 (inversion ∘ x)) a b)
    z (axis a)) = 0 from entry_divergence hg.stress _ hd b, mul_zero]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
