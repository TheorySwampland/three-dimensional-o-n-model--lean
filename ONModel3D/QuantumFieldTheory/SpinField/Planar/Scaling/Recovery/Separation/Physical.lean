module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window

/-! # Separated observations from a compact section in each large cube -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open Current.Lattice.Layer (load expField)
open Strong.Mesh (field)
open Cell (information)

variable {f k : SpinTest 2} {ε : ℝ}

open Strong.Magnetic (Window info)
variable {U V W X : Set (Point 2)}

/-- Every two compact supports can be separated inside each sufficiently
large physical cube by a compact subset of the observed open set. -/
def Separates (W U V : Set (Point 2)) : Prop :=
  ∀ A B : Set (Point 2), IsCompact A → A ⊆ U → IsCompact B → B ⊆ V →
    ∀ᶠ M : ℕ in atTop, ∃ K : Set (Point 2), IsCompact K ∧ K ⊆ W ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬JoinedIn (Metric.closedBall 0 (M:ℝ) \ K) x y

theorem load_support {b : Spacing} {x : Site} {c : Fin 2}
    (hx : load z b f x c ≠ 0) : location b x ∈ tsupport ⇑f := by
  apply subset_tsupport
  intro he
  have hn : f (location b x) c = 0 := by rw [he]; rfl
  exact hx (mul_eq_zero_of_right _ hn)

theorem Patch.finite (h : Patch W X) (b : Spacing) : (location b ⁻¹' X).Finite :=
  (Current.Lattice.Identify.location_finite h.compact b).subset
    (Set.preimage_mono subset_closure)

theorem off (f : Window U) (hd : Disjoint U W) (h : Patch W X)
    {b : Spacing} {x : Site} (hx : location b x ∈ X) :
    load z b f.val x = 0 := by
  funext c
  exact by_contra fun hn => Set.disjoint_left.mp hd
    (f.property.2 (load_support hn)) (h.subset (subset_closure hx))

/-- An arbitrary enlargement of each candidate patch is allowed, so the
remaining magnetic observations can be restored before selecting the shift. -/
theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hW : IsOpen W) (hu : Disjoint U W) (hv : Disjoint V W) (hs : Separates W U V)
    (F : Window U) (G : Window V) (he : 0 < ε) :
    ∃ (N : ℕ) (X : Shift N → Set (Point 2)), (∀ s, Patch W (X s)) ∧
      ∀ D : Shift N → Set (Point 2), (∀ s, Patch W (D s)) → (∀ s, X s ⊆ D s) →
        ∀ᶠ i in atTop, ∃ s, error ν.toMeasure (information (location (a i) ⁻¹' D s))
          (fun σ => Real.exp (field S z (a i) σ F.val))
          (fun σ => Real.exp (field S z (a i) σ G.val)) < ε := by
  obtain ⟨N,hn⟩ := select hν hS ha h hμ F.property.1 G.property.1 he
  have hs' := hs _ _ F.property.1.isCompact F.property.2 G.property.1.isCompact G.property.2
  obtain ⟨M,hm,K,hK,hk,hc⟩ := (hn.and hs').exists
  obtain ⟨r,X,hr,hX,hh⟩ := Grid.hits hW F.property.1.isCompact
    (hu.mono_left F.property.2) hK hk hc N
  refine ⟨N,X,hX,fun D hd hu' => ?_⟩
  filter_upwards [hm,ha.eventually_le_const hr] with i hi hi'
  let Y (s : Shift N) := ((hd s).finite (a i)).toFinset
  have hy (s) : (Y s : Set Site) = location (a i) ⁻¹' D s := Set.Finite.coe_toFinset _
  have hx : Hit Y (M * meshRadius (a i)) (load z (a i) F.val) (load z (a i) G.val) :=
    hh _ hi' (load z (a i) F.val) (load z (a i) G.val) Y
    (fun _ _ => load_support) (fun _ _ => load_support)
    (fun s => by rw [hy]; exact Set.preimage_mono (hu' s))
  obtain ⟨s,h₀⟩ := hi Y hx
    (fun s _ hx => off F hu (hd s) ((hd s).finite _ |>.mem_toFinset.mp hx))
    (fun s _ hx => off G hv (hd s) ((hd s).finite _ |>.mem_toFinset.mp hx))
  exact ⟨s,by rwa [hy] at h₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
