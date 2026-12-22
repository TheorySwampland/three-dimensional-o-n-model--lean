module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Perturb

/-! Apply the finite source estimate to arbitrary causal profiles, including the independent positive and negative magnetic sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

open MvPolynomial (affineLineRestriction)
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N}
  {P : MvPolynomial (Axis J N) ℝ} {e w x : Axis J N → ℝ}

theorem StableAt.interior (h : StableAt i d P) {l : List (Axis J N → ℝ)}
    (he : e ∈ future J i) (hl : ∀ v ∈ l, v ∈ future J i)
    (h₀ : 0 < l.length) (hd : l.length ≤ d) (hx : MvPolynomial.eval x P ≠ 0) :
    Bounded l.length (Pole.along x e (MvPolynomial.eval x P)⁻¹ P)
      (Pole.along x e (MvPolynomial.eval x P)⁻¹ (applyList l P)) := by
  exact Bounded.of_control ((h.walk he x hl hd).2.scale _ (inv_ne_zero hx)) h₀
    (by rw [eval_mul,eval_C,line_zero,inv_mul_cancel₀ hx]) (((h.2 _ he).2 x).C_mul _)

theorem StableAt.closed (h : StableAt i d P) {l : List (Axis J N → ℝ)}
    (he : e ∈ causal J i) (hl : ∀ v ∈ l, v ∈ causal J i)
    (h₀ : 0 < l.length) (hd : l.length ≤ d) (hx : MvPolynomial.eval x P ≠ 0) :
    Bounded l.length (Pole.along x e (MvPolynomial.eval x P)⁻¹ P)
      (Pole.along x e (MvPolynomial.eval x P)⁻¹ (applyList l P)) := by
  let w := beam (fun _ : J => 1) i
  have hw : w ∈ future J i := future_beam i (fun _ => one_pos)
  let r := (MvPolynomial.eval x P)⁻¹
  have hb (j : List (Axis J N → ℝ)) :
      Tendsto (fun s => Pole.along x (adjust w s e) r (applyList (j.map (adjust w s)) P))
        (𝓝[>] (0:ℝ)) (𝓝 (Pole.along x e r (applyList j P))) := by
    have ht := ((continuous_perturb h.1 j x e w r).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [show adjust w 0 = id from funext fun v => by
      simp [adjust],List.map_id,id_eq] using ht
  apply pass (hb []) (hb l)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsw := future_smul hw (show 0 < s from hs)
  have ht (v) (hv : v ∈ l.map (adjust w s)) : v ∈ future J i := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact causal_add_future (hl u hu) hsw
  simpa only [List.length_map] using! h.interior (causal_add_future he hsw) ht
    (by simpa using h₀) (by simpa using hd) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
