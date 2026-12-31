module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Interface.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Result
import Mathlib.Tactic.Linarith

/-! The sampled step limit with the integrated large-source
asymptotic. The lattice hypotheses and bare-axis normalization
are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

open Source.Lattice Motion Critical
open NonGaussian Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open Equator.Quiet.Profile.Primitive (Family Control)
open Equator.Quiet.Sphere (turn)

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ γ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℝ → Fin 3 → Observable} {A : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {T : Template b} {χ : Cutoff}

theorem step_limit
    (hν : IsFreeBoundaryState betaChi ν)
    (h : Family g ν Y O' V b t₀ E.β τ A) (hO : O ⊆ O') (hV : ∀ t, V t 2 = T.X t)
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (W : Width.Model u (fun i => terminal (z i).j)) (G : Identity E χ γ)
    {P : LengthPair} {d U : ℝ}
    (hU : AxialLaw u ν (fun i => terminal (z i).j) (stepReading E z (atVisit A z)) U)
    (hp : WeakPair (constantKernel (unitField P d)) (sourceSlope P d) d U)
    (hd : DifferentiablePair P) (hs : ∀ L x y, P L x y = P L y x)
    (hr : ∀ p, Carries P (turn p) (Equator.Quiet.Sphere.factor p))
    (hc : ∀ q ∈ domain, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x,
      Carries P (mapped q.1 q.2 x v) (multiplier q.1 q.2 x v))
    (hm : ∀ T > 0, ∀ ρ > 0, ∀ n t : ℝ,
      Measurable (fun z => Cap.profile (unitField P d) d T z (Cap.localized n ρ z) t))
    (hk : Represented (unitField P d) d)
    {a c l f B : ℝ} (ha : 0 < a) (hl : 0 < l) (hB : 0 < B)
    (hi : let w := limits E z a c l f B
      let H := frame ν V A z w
      let size := Sample.size E ∘ z
      Compared u (fun i => G.quotient (z i)) H w size ∧
      ∀ q ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] q) →
        (∀ᶠ h in 𝓝[>] (0 : ℝ), Separated u P H w size (Prod.fst ∘ y) (Prod.snd ∘ y) q.1 q.2 h) ∧
        ∀ ε > 0, ∀ n : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
          Tails u H w size (Prod.fst ∘ y) (Prod.snd ∘ y) ε n h) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
      9 * B ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun i => G.quotient (z (k i)) t s)
        atTop (𝓝 (Peak.Curvature.response I d s))) ∧
      ∀ ε > 0, ∀ᶠ i in atTop, Shell.mirror ν (T.X (z (k i)).j) (terminal (z (k i)).j) ≤
        (B + ε) * Sample.size E (z (k i)) := by
  have h₁ := hd.reflects hp.positive.ne' hs hr
  have h₂ := hk.variation hp.positive.ne' hd hm
  have h₃ (s : ℝ) (hs : 0 < s) := hk _ (Real.rpow_pos_of_pos hs (-(d / 2)))
  have h₄ := Source.Lattice.tested (Source.Lattice.visit hν h hO hz ht hv hu ha hl hB) hu hp.positive.ne' h₃ hc
    (fun q hq y hy => (hi.2 q hq y hy).1) (fun q hq y hy => (hi.2 q hq y hy).2)
  have hm' := hi.1.matches h₄ hp.positive.ne' hc (fun s hs => by
    filter_upwards [self_mem_nhdsWithin] with ε hε using h₃ s hs ε hε)
  have hterm : Tendsto (fun i => ((z i).j : ℝ)) u atTop :=
    (tendsto_atTop_mono (fun i => (hz i).depth_le) ht).mono_left hu
  obtain ⟨U',_,hU',hb⟩ := visit_axial hν Current.bounded_twist h hO hV hz ht hv hu W
  have he := hU.square hU' (tendsto_terminal.comp hterm)
  obtain ⟨k,hk',hlim,hbound⟩ :=
    (hp.moving h₁ h₂ hm').extract hu (fun i => (hz i).size_pos) hb
  refine ⟨k,hk',U,U' / 6,d,_,?_,hp.pairing,hlim,hbound⟩
  rw [he]
  linarith only [sq_nonneg U']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Lattice
end
