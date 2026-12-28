module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Cluster

/-! Construct the progress estimates of the close-cluster induction
directly from the point configuration. Only the two magnetic columns
and their comparison with the enlarged configurations remain as inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter Set
open Heat.Dyadic
open Geometry (enlarge Isolated Expanded)

/-- The terminal condition on the local word. -/
def Apart {J V : Type} [PseudoMetricSpace V] (x : J → V) (S a : ℝ) : Prop :=
  ∀ i j, i ≠ j → S ^ (-a) ≤ dist (x i) (x j)

/-- A fixed number of initial widths suffices. The premise for the
short-distance formulas refers to genuine dilations about one of the
insertions. The omitted distance product estimates are proved geometrically. -/
theorem Cluster.of_geometry {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : Type) [Fintype J] (m : ℕ) {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) :
    ∃ α > (0 : ℝ), ∀ᶠ S : ℝ in atTop,
      ∀ {X : Type} (pos : X → J → V) (v : X → ℝ) (K E : ℝ),
      (∀ x, Apart (pos x) S D) →
      (∀ x, ¬Apart (pos x) S a → ∀ b ∈ Icc α a, ∀ (A : Finset J) (i : J) (n : ℕ),
        i ∈ A → Isolated (pos x) A S b → m < n →
        (∀ j ≤ m, Expanded (pos x) (enlarge (pos x) A i ((2 : ℝ)^(n-j))) A S b) →
        ∃ (r s : List ℝ) (f g : ℕ → ℝ) (q P Q C : ℝ) (z : ℕ → X),
          Stable r ∧ Stable s ∧ r.length + s.length ≤ m ∧ q ∈ Ico (0 : ℝ) 1 ∧
          Remainder r f P q ∧ Remainder s g Q q ∧ 0 ≤ C ∧ price (r ++ s) * C ≤ K ∧
          (price s * P + price r * Q)/(1-q) ≤ E ∧ |v x| ≤ |f n - g n| ∧
          ∀ j ≤ r.length + s.length,
            pos (z j) = enlarge (pos x) A i ((2 : ℝ)^(n-j)) ∧ |f j - g j| ≤ C * |v (z j)|) →
      Cluster (fun x => Geometry.product (pos x)) v (fun x => Apart (pos x) S a)
        S α (D * Fintype.card (J × J)) K E := by
  obtain ⟨α, hα, hg⟩ := Geometry.expansion (X := V) J m ha
  refine ⟨α, hα, ?_⟩
  filter_upwards [hg, eventually_gt_atTop 1] with S ht hS X pos v K E hsep hrec
  refine ⟨fun x => Geometry.product_bounds hS hD (hsep x), fun x hx => ?_⟩
  have hn : ∃ i j, i ≠ j ∧ dist (pos x i) (pos x j) < S ^ (-a) := by
    unfold Apart at hx
    push Not at hx
    exact hx
  obtain ⟨b, hb, A, i, n, hi, hiso, hmn, he⟩ := ht (pos x) hn
  obtain ⟨r, s, f, g, q, P, Q, C, z, hr, hs, hm, hq, hf, hg', hc, hk, herr, hv, hz⟩ :=
    hrec x hx b hb A i n hi hiso hmn (fun j hj => (he j hj).1)
  refine ⟨r, s, f, g, q, P, Q, C, n, z, hr, hs, hq, hf, hg', hc, hk, herr, hv, fun j hj =>
    ⟨?_, (hz j hj).2⟩⟩
  rw [(hz j hj).1]
  exact (he j (hj.trans hm)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
