module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.SampledCut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Lower

/-! A binary tail uniform in scale, box size and digit depth for the
actual outside probe and moving disk, and finiteness along a refinement. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set MeasureTheory Metric Real UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
open scoped Topology

variable {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {ω : ℕ → Circle × ℂ}
  {s r : ℝ} {R T : Set ℂ}

private theorem patch_soft {A B : Light.Patch} {C p : ℝ} {i n k : ℕ}
    (h : Disjoint (A i n) (B i n))
    (hs :
      let ρ := Mutual.finiteJoint (Plane.data (Plane.sample n))
        (Plane.block k (Plane.layer n)) (Plane.block_disjoint k h)
      Soft ρ (Mutual.product ρ) C p) :
    Soft (Light.Patch.joint A B (i,n,k)) (Mutual.product (Light.Patch.joint A B (i,n,k))) C p := by
  let F (D : Finset Sweep.Site) (hD : Disjoint (A i n) D) :=
    let ρ := Mutual.finiteJoint (Plane.data (Plane.sample n))
        (Plane.block k (Plane.layer n)) (Plane.block_disjoint k hD)
    Soft ρ (Mutual.product ρ) C p
  have he : Light.Patch.remove A B i n = B i n := Finset.sdiff_eq_self_of_disjoint h.symm
  have hF (D) (hD : Disjoint (A i n) D) (hd : D = B i n) : F D hD := by
    subst D
    exact hs
  exact hF _ disjoint_sdiff_self_right he

theorem soft_sampled (ht : Tendsto t U atTop) (hx : Tendsto x U (𝓝 s))
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hR : Window R) (hT : IsOpen T)
    (hWT : Window T) (hr : exp s < r) (hRT : closure R ⊆ T)
    (hd : Disjoint (closure T) (closedBall 0 r)) :
    ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧ ∀ᶠ j in Light.mesh U,
      let ρ := Light.Patch.joint (test t ω R) (center t x ω) j
      Soft ρ (Mutual.product ρ) C p := by
  obtain ⟨p,K,d,hp,hK,_,hc⟩ := sampled_cut (ω := ω) ht hx hω hR hT hWT hr hRT hd
  obtain ⟨C,hC,hs⟩ := Tail.digit hp hK
  refine ⟨p,C,hp,hC,Light.eventually_mesh.mpr ?_⟩
  filter_upwards [hc] with i hi
  filter_upwards [hi] with n hn
  obtain ⟨hsep,h₁,h₂,hm₁,hm₂,hm₃⟩ := hn
  let A := test t ω R i n
  let B := center t x ω i n
  let Z := collar n (ω i) (exp (t i)*d) A
  let W := collar n (ω i) (exp (t i)*d) B
  have hAB : Disjoint A B := hsep.mono Finset.subset_union_right Finset.subset_union_right
  have hZW : Disjoint Z W := hsep.mono Finset.subset_union_left Finset.subset_union_left
  have hcross : Disjoint (A ∪ B) (Z ∪ W) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨h₁.left.symm,
      hsep.mono Finset.subset_union_right Finset.subset_union_left⟩,
      Finset.disjoint_union_right.mpr ⟨hsep.symm.mono Finset.subset_union_right Finset.subset_union_left,
        h₂.left.symm⟩⟩
  exact (hs hAB hZW hcross h₁ h₂ hm₁ hm₂ hm₃).mono fun _ hk => patch_soft hAB hk

open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.PulseWord.Algebra

/-- The uniform tail supplies the information bound needed for inner
recovery on a fixed refinement of the original mesh. -/
theorem finite_of_soft {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H} {l : Filter Light.Index} [l.NeBot] {A B : Light.Patch}
    (hΩ : ‖Ω‖ = 1) (hStrong : Light.Strong l (Light.Patch.joint A B) Ω P Q)
    {C p : ℝ} (hp : 1 < p) (hs : ∀ᶠ j in l,
      let ρ := Light.Patch.joint A B j
      Soft ρ (Mutual.product ρ) C p) : FiniteInfo Ω P Q := by
  refine hStrong.finite (Light.Patch.positive _ _) (Light.Patch.normalized _ _) hΩ
    (C := ∫ t in Ioi 0, Envelope.bound C p t) ?_
  filter_upwards [hs] with j hj
  have hpos := Light.Patch.positive A B j
  have htr := Light.Patch.normalized A B j
  rw [Mutual.info_eq_relativeEntropy hpos htr]
  exact setIntegral_mono_on (Mutual.integrableOn_product hpos htr) (Envelope.integrable C hp)
    measurableSet_Ioi (fun _ ht => hj.dominated hpos (Mutual.product_posSemidef hpos) htr ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
