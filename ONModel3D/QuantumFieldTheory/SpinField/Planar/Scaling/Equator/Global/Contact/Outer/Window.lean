module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.ExtendTrial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! A comparison through fixed-size records transfers outer product
tests to the intermediate window and then to the original patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter MeasureTheory Metric StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open Loop.Time.Light
open Loop.Time.Lower.Contact (test)
open NonGaussian (betaChi)
open scoped Topology

def sites (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (A : Set ℂ) (i : ℕ) : Finset Sweep.Site :=
  test t ω A i 0

/-- Each sequence approaching the chosen orientation admits a
fixed-size free-state comparison frequently at each accuracy. -/
def WindowComparison (ν : ProbabilityMeasure (SpinConfiguration 2))
    (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (F G P Q : Set ℂ) (a : Circle) : Prop :=
  ∀ s : ℕ → ℕ, Tendsto s atTop atTop → Tendsto (fun j => (ω (s j)).1) atTop (𝓝 a) →
    ∀ δ : ℝ, 0 < δ → ∃ c d : ℕ, ∃ᶠ j in atTop,
      ∃ hp : sites t ω F (s j) ⊆ sites t ω P (s j),
      ∃ hq : sites t ω G (s j) ⊆ sites t ω Q (s j),
      ∃ hd : Disjoint (sites t ω P (s j)) (sites t ω Q (s j)),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ := Plane.data ν
        let D := Plane.block m (Plane.layer n)
        Channel.Via (Fin c) (Fin d) δ (finiteJoint μ D (Plane.block_disjoint m (hd.mono hp hq)))
          (finiteJoint μ D (Plane.block_disjoint m hd))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {t : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {A B F G P Q : Set ℂ} {a : Circle} {Z : ℝ → ℝ}

/-- First use the fixed-size lift between the intermediate and outer
patches, then restrict the intermediate tests to the actual inner sites. -/
theorem window_of_sites (hν : IsFreeBoundaryState betaChi ν) (hU : (U : Filter ℕ) ≤ atTop)
    (hV : (V : Filter Index) ≤ mesh U) (ha : Tendsto (fun i => (ω i).1) U (𝓝 a))
    (hsite : ∀ᶠ i in U, sites t ω A i ⊆ sites t ω F i ∧ sites t ω B i ⊆ sites t ω G i ∧
      Disjoint (sites t ω F i) (sites t ω G i))
    (hp : Products (V : Filter Index) ((test t ω P).joint (test t ω Q)) Z)
    (h : WindowComparison ν t ω F G P Q a) :
    Test (V : Filter Index) ((test t ω A).joint (test t ω B)) Z := by
  let L := atTop ⊓ comap (fun i => (ω i).1) (𝓝 a)
  have hL : (U : Filter ℕ) ≤ L := le_inf hU ha.le_comap
  have hLift := Channel.Tail.lift_select (A := sites t ω F) (B := sites t ω G)
    (P := sites t ω P) (Q := sites t ω Q) hν hV hL fun s hs =>
      h s (tendsto_inf.mp hs).1
        ((tendsto_comap_iff (f := s) (g := fun i : ℕ => (ω i).1)).mp (tendsto_inf.mp hs).2)
  have ht : Test (V : Filter Index) ((test t ω F).joint (test t ω G)) Z := hLift.test hp
  refine Loop.Time.Lower.Contact.test_restrict ht (Filter.Eventually.filter_mono hV ?_)
  apply eventually_mesh.mpr
  filter_upwards [hsite] with i hi
  refine (Plane.Limit.eventually_layer (sites t ω F i ∪ sites t ω G i)).mono fun n hn => ?_
  exact .of_forall fun _ => ⟨hi.1,hi.2.1,hi.2.2,hn⟩

private theorem bounded_magnify {S : Set ℂ} (hS : Bornology.IsBounded S) {N : ℝ}
    (hN : 0 < N) : Bornology.IsBounded (Sweep.magnify N S) := by
  obtain ⟨R,hR⟩ := hS.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨N * R,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hN]
  exact mul_le_mul_of_nonneg_left (hR _ hz) hN.le

/-- For bounded intermediate windows, the geometric inclusions and
disjointness give the actual site restrictions. -/
theorem window (hν : IsFreeBoundaryState betaChi ν) (hU : (U : Filter ℕ) ≤ atTop)
    (hV : (V : Filter Index) ≤ mesh U) (ha : Tendsto (fun i => (ω i).1) U (𝓝 a))
    (hA : A ⊆ F) (hB : B ⊆ G) (hF : F ⊆ P) (hG : G ⊆ Q) (hd : Disjoint P Q)
    (hf : Bornology.IsBounded F) (hg : Bornology.IsBounded G)
    (hp : Products (V : Filter Index) ((test t ω P).joint (test t ω Q)) Z)
    (h : WindowComparison ν t ω F G P Q a) :
    Test (V : Filter Index) ((test t ω A).joint (test t ω B)) Z := by
  refine window_of_sites hν hU hV ha (.of_forall fun i => ?_) hp h
  let N := Real.exp (t i)
  have hN : 0 < N := Real.exp_pos _
  have hf' := bounded_magnify hf hN
  have hg' := bounded_magnify hg hN
  have hd' : Disjoint (Sweep.magnify N F) (Sweep.magnify N G) :=
    Set.disjoint_image_image fun _ hx _ hy he =>
      Set.disjoint_left.mp (hd.mono hF hG) hx ((smul_right_injective ℂ hN.ne' he).symm ▸ hy)
  exact ⟨Sweep.sites_mono hf' (Set.image_mono hA) (ω i),
    Sweep.sites_mono hg' (Set.image_mono hB) (ω i),
    Finset.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp hd' ((Sweep.mem_sites hf').mp hx) ((Sweep.mem_sites hg').mp hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
