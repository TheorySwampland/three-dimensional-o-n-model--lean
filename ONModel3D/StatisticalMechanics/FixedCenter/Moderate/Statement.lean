module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Ratio
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Recursion

/-! The statements exchanged between the parts of the proof for at least twelve
components, see research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {N : ℕ+}

section Domination

/-- Differences of a one-site reading across the edges are dominated by a Gaussian,
for every common positive one-site weight. -/
def Dominated (β : ℝ) (F : Spin N → ℝ) (C : ℝ) : Prop :=
  ∀ (k : ℕ) (w : C(Spin N, ℝ)), (∀ s, 0 < w s) → ∀ g : DyadicTorus k × Fin 3 → ℝ,
    (∫ σ, Real.exp (∑ e, g e * (F (σ e.1) - F (σ (Large.target (dyadicProjection k) e)))) *
        (Real.exp (Large.action β (dyadicProjection k) σ) * ∏ x, w (σ x))
          ∂prior (DyadicTorus k) N) ≤
      Real.exp (C * ∑ e, g e ^ 2) *
        ∫ σ, Real.exp (Large.action β (dyadicProjection k) σ) * ∏ x, w (σ x)
          ∂prior (DyadicTorus k) N

variable {a b : Fin N} (hab : a ≠ b)

/-- The weight of the pendant projection `z` at the lattice spin `s`. -/
def density (z : Disc a b) (s : Spin N) : ℝ :=
  ∫ x : Circle, Real.exp ⟪s.val, (joinSpin hab (z, x)).val⟫_ℝ ∂XY.uniform

def Domination (β : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  (∀ c : Fin N, Dominated β (fun s : Spin N => s.val c) C) ∧
    ∀ z : Disc a b, Dominated β (density hab z) C

end Domination

section Record

variable {a b : Fin N} (hab : a ≠ b) (β : ℝ)

/-- The coordinate `c` of the spin at `v`. -/
def coordinate {I : Type} (v : I) (c : Fin N) (σ : I → Spin N) : ℝ := (σ v).val c

/-- Families of sets of read pendants, known from what they have read, with measurable
level sets. -/
def Reads {T : Type} [Fintype T] [DecidableEq T] (a b : Fin N)
    (R : (T → Bool) → (Vertex T → Spin N) → Finset (Vertex T)) : Prop :=
  ∀ ω, Adapted a b (R ω) ∧ (∀ S, MeasurableSet {σ | R ω σ = S}) ∧ ∀ σ, R ω σ ⊆ chosen ω

/-- Sparse records predict a mean-zero lattice coordinate only weakly. -/
def PredictionBound : Prop := ∀ e : ℝ, 0 < e → e < 1/2 → ∃ C : ℝ, 0 < C ∧
  ∀ h₀ ε : ℝ, 0 < h₀ → 0 < ε → ∀ᶠ k in atTop, ∀ h ∈ Set.Icc h₀ 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∀ p : ℝ, 0 < p → p ≤ 1/2 → h ≤ p → s ≤ p →
      ∀ R : (DyadicTorus k → Bool) → _ → Finset (Vertex (DyadicTorus k)), Reads a b R →
        ∀ (x : DyadicTorus k) (c : Fin N), c ≠ a →
          ∑ ω, coin p ω * mean (dyadicAction β a b k s h) (fun σ =>
            look hab (dyadicAction β a b k s h) (coordinate (.inl x) c) (R ω σ) σ ^ 2) ≤
              C * p ^ e + ε

/-- The predicted magnetization of a lattice spin has a small tail. -/
def TailBound : Prop := ∀ e : ℝ, 0 < e → e < 1/2 → ∃ C : ℝ, 0 < C ∧
  ∀ h₀ ε : ℝ, 0 < h₀ → 0 < ε → ∀ᶠ k in atTop, ∀ h ∈ Set.Icc h₀ 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∀ p : ℝ, 0 < p → p ≤ 1/2 → h ≤ p → s ≤ p →
      ∀ r ∈ Set.Icc h₀ 1, p * Real.log (2 / p) ^ 2 ≤ r ^ 4 →
        ∀ R : (DyadicTorus k → Bool) → _ → Finset (Vertex (DyadicTorus k)), Reads a b R →
          ∀ x : DyadicTorus k,
            ∑ ω, coin p ω * mean (dyadicAction β a b k s h) (fun σ =>
              if r ≤ |look hab (dyadicAction β a b k s h) (coordinate (.inl x) a) (R ω σ) σ -
                mean (dyadicAction β a b k s h) (coordinate (.inl x) a)| then 1 else 0) ≤
                  C * p * r ^ (-(6 - 4 * e)) * Real.log (2 / p) ^ 2 + ε

/-- The planar anisotropy inside the easy plane is small. -/
def AnisotropyBound (c : Fin N) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ h₀ ε : ℝ, 0 < h₀ → 0 < ε → ∀ᶠ k in atTop, ∀ h ∈ Set.Icc h₀ 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
    mean (dyadicAction β a b k s h) (fun σ => (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2) ≤
      C * (s ^ (1/3 : ℝ) + h ^ 2) + ε

/-- The variance of the total square of an outer coordinate is bounded by the costs of
one sweep through the pendants. -/
def SweepBound (c : Fin N) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (k : ℕ) (e : Fin (Fintype.card (DyadicTorus k)) ≃ DyadicTorus k) (s h p l : ℝ),
    0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 → 0 < p → p ≤ 1 → 0 < l → l ≤ 1 →
      let H := dyadicAction β a b k s h
      covariance H (square c) (square c) ≤ C * ∑ n, ∑ ω, coin p ω * mean H (fun σ =>
        cost h p l (look hab H (coordinate (.inr (e n)) a) (visited hab H e l ω σ n) σ)
          (look hab H (fun η => coordinate (.inr (e n)) a η * coordinate (.inr (e n)) c η)
            (visited hab H e l ω σ n) σ))

end Record

section Pressure

variable (β : ℝ) (a b c : Fin N)

/-- The variance estimate at small field and small anisotropy. -/
def VarianceBound : Prop := ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
  ∀ h₀ ε : ℝ, 0 < h₀ → 0 < ε → ∀ᶠ k in atTop, ∀ h ∈ Set.Icc h₀ 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∀ u : ℝ, 0 < u → u ≤ u₀ → u ^ 23 = h * level β a b k s h → s ≤ u ^ 19 →
      u ^ 2 ≤ 4 * level β a b k s h →
        h * level β a b k s h * spread β a b c k s h ≤
          C * (u ^ 8 * (1 + (level β a b k s h / u) ^ 2)) + ε

/-- The pressure increase of a homogeneous easy plane in the isotropic torus. -/
def PressureBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ k in atTop,
  Real.log (mean (Large.action β (dyadicProjection k)) (fun σ : DyadicTorus k → Spin N =>
    Real.exp (s * ∑ x, (planar a b (σ x) - 2 / N)))) ≤
      C * s ^ (23/19 : ℝ) * Fintype.card (DyadicTorus k)

end Pressure

section Exchange

/-- The rotations of six orthogonal planes by a large multiple of a table, compared with
six times the rotation of one plane by the table. The error reads the planar anisotropy
of the law which is tilted in one plane. -/
def ExchangeBound (N : ℕ+) (D : ℝ) : Prop := ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (u v : E → I) (J : E → ℝ),
    (∀ e, u e ≠ v e) → (∀ e, 0 ≤ J e) →
    (∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) →
    ∀ (P : Large.Plane.Family N (Fin 6)) (g : E → ℝ), (∀ e, |g e| ≤ 1) →
      ∀ (j : ℕ) (t : ℝ), 0 < t → 2 ^ j * p * t ≤ 1 → ∀ η : ℝ, t ^ 2 ≤ η → η ≤ 1 →
        (∀ l, mean (exchange u v J) (fun σ =>
          Large.Plane.localRatio (P.first l) (P.second l) u v J 0 (fun e => t * g e) σ *
            ∑ i, (planar (P.first l) (P.second l) (σ i) - 2 / N)) ≤
          η * Fintype.card I * mean (exchange u v J)
            (Large.Plane.localRatio (P.first l) (P.second l) u v J 0 fun e => t * g e)) →
        6 * p * 4 ^ j * Large.gain u v J (P.first 0) (P.second 0) (exchange u v J)
            (fun e => t * g e) ≤
          Real.log (Large.Plane.familyRatio P u v J (exchange u v J)
            fun _ e => 2 ^ j * p * t * g e) + C * η * Real.log (2 / η) * Fintype.card I

/-- The recursion between two rotations whose logarithms have a fixed ratio. -/
def RateStep (β : ℝ) (i j : Fin N) : Prop := ∃ ρ b δ C t₀ : ℝ,
  0 < ρ ∧ ρ < b ∧ b < 1 ∧ 0 < δ ∧ 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
    ∃ w : ℝ, t ^ b ≤ w ∧ w ≤ 2 * t ^ b ∧ w ≤ 1 ∧
      Large.bulkRate β i j t ≤ ρ * Large.bulkRate β i j w + C * t ^ δ

end Exchange

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate
end
