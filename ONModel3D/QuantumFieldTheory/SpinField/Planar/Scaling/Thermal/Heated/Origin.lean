module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Vanishing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Annulus

/-! The two columns used in the local elimination have the same
limit under contraction at the critical magnetic exponent. The
constant is bounded below by the uncontracted neutral reading.
No identification of the limiting law at vanishing dose is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian Set
open QFTInfra.Foundation (Point)
open Reheat (profile kernel)
open scoped Topology

variable {N : ℕ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {t d C Δ e s : ℝ} {P Q : FieldLaw 2}
    {c : Point 2} {r : ℕ → ℝ}

theorem common (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hd : Bond.Detected Q Δ e) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (hC : 0 ≤ C) (hc : PairCost P Δ C) (hΔ : 0 < Δ)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hs : Far N s) (x : Table N s) (hD : d ∈ Ioc (0:ℝ) 1)
    (hsep : ∀ i j, i ≠ j → d ≤ dist (x.x i) (x.x j)) (hc' : ‖c‖ ≤ N+3)
    (hr : ∀ j, r j ∈ Ioc (0:ℝ) 1) (hm : Antitone r) (hr₀ : Tendsto r atTop (𝓝 0)) :
    ∃ Z : ℝ, x.plain P x.x ≤ Z ∧
      Z ≤ 2^(2*x.n) * Component.wickCost (2*x.n) C / d ^ (Δ*(2*x.n:ℕ)) ∧
      Tendsto (fun j => (r j) ^ (Δ*(2*x.n:ℕ)) * x.plain P (inward x.x c (r j))) atTop (𝓝 Z) ∧
      Tendsto (fun j => (r j) ^ (Δ*(2*x.n:ℕ)) * x.marked P (inward x.x c (r j))) atTop (𝓝 Z) := by
  have hT := hb.tendsto_T hν hp
  let l := Sign.neutral x.n
  obtain ⟨Z,hl,hu,hlim⟩ := constant hf hν hS hp hb hd h ht hC hc l hsep hD c hr hm
  refine ⟨Z,hl,hu,hlim,?_⟩
  have hdist := hs.separated x hc'
  have hfar : 1 < margin N * s :=
    (show (1:ℝ) < N+3 by linarith only [Nat.cast_nonneg (α := ℝ) N]).trans_le hs
  have hconn := vanishing hν hS hp h hT ht.le hC hc hΔ hz hg l hD hsep
    (hfar.trans_le hdist.2.2.1) (hfar.trans_le hdist.2.2.2) hdist.1 hr hr₀
  let U := profile P (Critical.Interaction.radius (x.left-x.right))
  have hne : x.left - x.right ≠ 0 := sub_ne_zero.mpr hdist.1
  have hU : 0 < U := hg.positive _ (Collision.radius_pos hne)
  have he : kernel P (x.left-x.right) = U :=
    Reheat.kernel_radial hν hS hp h hT ht.le hz _ hne
  have htend := hlim.add (hconn.div_const U)
  rw [zero_div,add_zero] at htend
  refine htend.congr fun j => ?_
  rw [reading,connected,he]
  change _ + _ * (Sign.product P l (Fin.cons x.left (Fin.cons x.right _)) - _) / U =
    _ * (Sign.product P l (Fin.cons x.left (Fin.cons x.right _)) / U)
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
