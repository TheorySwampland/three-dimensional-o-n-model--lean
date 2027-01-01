module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Node

/-! Choose the primitive as a function of the prepared state on a
fixed finite chart. At the zero vector the vacuum is used as the
unit representative. Its contribution vanishes after rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

open Twist.Fan (before after angle)
open Cap.Local (ray)

local notation "V₀" => Exact.outer q u t
local notation "G₀" => family k N p q t

def ResolvesAll (V : Set ℂ) (D : ι → Set ℂ) (k N : ℕ) (p q t : ℝ) : Prop :=
  let W := Fan.window k (Exact.multiplier t)
  ∀ n ≤ N, ∀ j < count k n,
    Resolves V D (before p q (angle k n j) (Fan.parent W n j)) ∧
    Resolves V D (after p q (angle k n j) (Fan.width k n) (W n j))

structure Row (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (k N : ℕ)
    (p q u t b : ℝ) (D : ι → Set ℂ) (f : H → Finset (Finset ι) → ℝ) : Prop where
  support : ResolvesAll (Exact.outer q u t) D k N p q t
  mesh : b ≤ Fan.width k N
  unit : ‖Ω‖ = 1
  table : ∀ x, Blend.Prepared (outside M u) Ω x → Table M (ray Ω x) Ω (Exact.outer q u t) q b D (f x)

variable [TopologicalSpace.SeparableSpace H]

theorem Setting.row (s : Setting M k N p q u t c) (h : Input M Ω)
    (d : Listing V₀ D) (hd : ResolvesAll V₀ D k N p q t)
    (hb : 0 < b) (hu : b ≤ u/8) (ha : b ≤ Fan.width k N)
    (hf : Fine (tile V₀ D) (b/8/4)) : ∃ f, Row M Ω k N p q u t b D f := by
  classical
  have he (x : H) : ∃ f, Blend.Prepared (outside M u) Ω x →
      Table M (ray Ω x) Ω V₀ q b D f := by
    by_cases hx : Blend.Prepared (outside M u) Ω x
    · have hr : Blend.Prepared (outside M u) Ω (ray Ω x) := by
        by_cases hz : x = 0
        · rw [ray,ite_eq_left hz]
          exact ⟨1,one_mem _,by simp⟩
        rw [← (Local.ray_spec h.unit x).given hz]
        exact hx.smul _
      obtain ⟨Y,hY,hy⟩ := hr
      have hn := (Local.ray_spec h.unit x).unit
      rw [hy] at hn
      obtain ⟨f,ht⟩ := s.table h d hb hu hf hY hn
      exact ⟨f,fun _ => hy.symm ▸ ht⟩
    exact ⟨0,fun hp => (hx hp).elim⟩
  choose f hF using he
  exact ⟨f,hd,ha,h.unit,hF⟩

theorem Setting.realize (s : Setting M k N p q u t c) (h : Input M Ω)
    (hb : 0 < b) (hu : b ≤ u/8) (ha : b ≤ Fan.width k N) :
    ∃ K : Finset ℂ, ∃ f, Row M Ω k N p q u t b (overlay V₀ G₀ b K) f := by
  obtain ⟨K,hK⟩ := cover (V := V₀) isBounded_ball hb
  have hc := Circles.ball (0:ℂ) s.radius
  have d := s.listing.overlay isOpen_ball hc hb K
  have g := d.chart h.net isOpen_ball isBounded_ball
  exact ⟨K,s.row h d (fun _ hn _ hj => elements g hn hj) hb hu ha
    (hK.diameter s.listing isOpen_ball hc hb)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
