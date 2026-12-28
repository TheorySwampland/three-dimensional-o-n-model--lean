module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor

/-! A common separated single-bond limit for the mass budget and
the magnetic trials. Every label of every word has one magnetic
multiplier. The extra inverse heat unit belongs to the bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Stress (position)
open scoped Topology

abbrev SingleBond := (n : ℕ) → (Fin n → Bool) → Config 2 n → Point 2 → ℝ → ℝ

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2} {n : ℕ}

def inserted (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (i : ℕ)
    (s : Fin n → Bool) (x : Fin n → Site) (z : Site) (j : Fin 3) (w : ℝ) : ℝ :=
  Layer.multiplier h i ^ n * (Unit.p ν (u i))⁻¹ *
    ProbabilityTheory.covariance (Heat.cosine (Sign.charge s x)) (bondValue 2 (z,j))
      (Reheat.row (Unit.T ν) (t+w) (u i)).toMeasure

/-- Sequential form of the local limit. The continuum field need
not be specified at a moving dose, and the direction does not occur
in the limiting value. -/
def Insertion (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (E : SingleBond) : Prop :=
  ∀ (n : ℕ) (s : Fin n → Bool) (y : Config 2 n) (v : Point 2), Function.Injective y →
    (∀ i, v ≠ y i) → ∀ w ≥ (0:ℝ), ∀ (k : ℕ → ℕ) (x : ℕ → Fin n → Site)
      (z : ℕ → Site) (b : ℕ → ℝ), Tendsto k atTop atTop →
      Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) ∘ x i) atTop (𝓝 y) →
      Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) (z i)) atTop (𝓝 v) →
      Tendsto b atTop (𝓝[Set.Ici 0] w) →
      ∀ j : Fin 3, Tendsto (fun i => inserted h (k i) s (x i) (z i) j (b i))
        atTop (𝓝 (E n s y v w))

variable {h : HeatedLimit ν S p (Unit.T ν) t u Q P} {E : SingleBond}

theorem Insertion.moving (he : Insertion h E)
    {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    (s : Fin n → Bool) {y : Config 2 n} {v : Point 2} (hy : Function.Injective y)
    (hv : ∀ i, v ≠ y i) {w : ℝ} (hw : 0 ≤ w)
    {k : I → ℕ} {x : I → Fin n → Site} {z : I → Site} {b : I → ℝ}
    (hk : Tendsto k l atTop)
    (hx : Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) ∘ x i) l (𝓝 y))
    (hz : Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) (z i)) l (𝓝 v))
    (hb : Tendsto b l (𝓝[Set.Ici 0] w)) (j : Fin 3) :
    Tendsto (fun i => inserted h (k i) s (x i) (z i) j (b i))
      l (𝓝 (E n s y v w)) :=
  tendsto_iff_seq_tendsto.mpr fun a ha =>
    he n s y v hy hv w hw (k ∘ a) (x ∘ a) (z ∘ a) (b ∘ a)
      (hk.comp ha) (hx.comp ha) (hz.comp ha) (hb.comp ha) j

theorem Insertion.fixed (he : Insertion h E)
    {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    (s : Fin n → Bool) {y : Config 2 n} {v : Point 2} (hy : Function.Injective y)
    (hv : ∀ i, v ≠ y i)
    {k : I → ℕ} {x : I → Fin n → Site} {z : I → Site}
    (hk : Tendsto k l atTop)
    (hx : Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) ∘ x i) l (𝓝 y))
    (hz : Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) (z i)) l (𝓝 v))
    (j : Fin 3) :
    Tendsto (fun i => Layer.observed h (k i) n (Sign.charge s (x i)) (z i,j))
      l (𝓝 (E n s y v 0)) := by
  have ht := he.moving s hy hv (w := 0) le_rfl hk hx hz
    (tendsto_const_nhdsWithin (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)) j
  simpa only [inserted,Layer.observed,add_zero] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
