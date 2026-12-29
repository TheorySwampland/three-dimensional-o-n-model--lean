module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Descent

/-! # Descent on the product-one surface

Sorting a charge word preserves the product of the radii. In the
descent step both endpoints of the auxiliary dipole lie on the unit
sphere, so the enlarged tuple stays on the same surface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open Reflect (channel sites_lattice plus minus order count bijective)
open FirstZero.Ball (Analytic)
open UniqueCFT.Kelvin (positions)
open Stress.Fusion.Charge (signs)
open scoped Topology

def Mirror (K : Kernel 2) (n : ℕ) : Prop :=
  ∀ (s : Fin n → Bool) (x : Config 2 n), Surface x →
    channel K s (positions x) = channel K s x

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n m : ℕ} {K : Kernel 2}

private theorem sorted {i j : ℕ} (hi : i = m) (hj : j = m)
    (h : ∀ x : Config 2 (m+m), Surface x → entry Q (positions x) = entry Q x)
    (y : Config 2 (i+j)) (hy : Surface y) :
    channel (normalizedKernel Q) (signs i j) (positions y) =
      channel (normalizedKernel Q) (signs i j) y := by
  subst i j
  exact h y hy

theorem Mirror.of_entry (hν : IsFreeBoundaryState betaChi ν) (ha : Visible.Samples ν Q)
    (h : ∀ x : Config 2 (m+m), Surface x → entry Q (positions x) = entry Q x) :
    Mirror (normalizedKernel Q) (m+m) := by
  obtain ⟨_,_,ht⟩ := ha
  intro s x hx
  by_cases he : (plus s).length = (minus s).length
  · have hc := count s
    have hy : Surface (x ∘ order s) :=
      ⟨hx.1.comp (bijective s).1,
        ((Equiv.ofBijective (order s) (bijective s)).prod_comp
          (fun i => radius (x i))).trans hx.2⟩
    rw [ht.sort hν (sites_lattice ν) s hx.inverse.1,ht.sort hν (sites_lattice ν) s hx.1]
    exact sorted (by omega) (by omega) h _ hy
  rw [ht.unbalanced hν (sites_lattice ν) he hx.inverse.1,
    ht.unbalanced hν (sites_lattice ν) he hx.1]

theorem Mirror.down (h : Mirror K (n+2)) (hf : Fuse.Bounded K) (hk : Analytic K)
    (hs : Fuse.Singular K) : Mirror K n := by
  intro s x hx
  obtain ⟨a,ha,hax,ht⟩ := Fuse.circle x
  have hv : Tendsto id (𝓝[≠] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ b in 𝓝[≠] a, a ≠ b :=
    by filter_upwards [self_mem_nhdsWithin] with _ hb; exact Ne.symm hb
  have hm : ∀ᶠ b in 𝓝[≠] a, ∀ i, b ≠ x i :=
    eventually_all.mpr fun i => hv.eventually (eventually_ne_nhds (hax i))
  refine tendsto_nhds_unique_of_frequently_eq
    (hf.ratio hk s hx.inverse.1 (Fuse.apart ha hax) hv hn (hs a))
    (hf.ratio hk s hx.1 hax hv hn (hs a)) ?_
  refine (ht.and_eventually (hn.and hm)).mono ?_
  rintro b ⟨hb,hne,hb'⟩
  have hy : Surface (Fuse.prepend a b x) := by
    refine ⟨Fuse.distinct hx.1 hne hax hb',?_⟩
    simpa only [size,Fuse.prepend,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      ha,hb,one_mul] using hx.2
  have he := h (Fuse.extend s) _ hy
  rw [Fuse.inversion_prepend ha hb] at he
  simp only [id_eq,he]

theorem Mirror.lower (h : Mirror K (m+m)) (hf : Fuse.Bounded K) (hk : Analytic K)
    (hs : Fuse.Singular K) (hn : n ≤ m) : Mirror K (n+n) := by
  induction m,hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [show m.succ+m.succ = m+m+2 by omega] at h
    exact ih (h.down hf hk hs)

theorem mirror_of_sparse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1)
    (h : ∃ᶠ m in atTop, ∀ x : Config 2 (m+m), Surface x → entry Q (positions x) = entry Q x)
    {n : ℕ} (hn : Even n) : Mirror (normalizedKernel Q) n := by
  obtain ⟨k,rfl⟩ := hn
  obtain ⟨_,hm,hkm⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
  have ha := Visible.samples hν hS hp hu hQ
  exact (Mirror.of_entry hν ha hm).lower (ha.bounded hν) (normalized_analytic hν hS hp hQ)
    (Visible.normalized_singular hν hS hp hQ hu) hkm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
end
