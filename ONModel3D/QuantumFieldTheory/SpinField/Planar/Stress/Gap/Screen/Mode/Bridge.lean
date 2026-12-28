module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Agreement

/-! # From a continuum pairing identity to a two-table comparison -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

variable {f g : ℕ → Site → Site} {w v : ℕ → Site → ℝ}
    {U V : Point 2 → Point 2} {α β : Point 2 → ℝ}
    {τ : ℕ → ℕ} {T : Hilbert K Δ →L[ℝ] Hilbert K Δ}

def PairRule (K : Kernel 2) (Δ : ℝ) (T : Hilbert K Δ →L[ℝ] Hilbert K Δ)
    (F G : Point 2 → Point 2) (φ ψ : Point 2 → ℝ) (U V : Point 2 → Point 2)
    (α β : Point 2 → ℝ) : Prop :=
  ∀ m k (l : Fin m → Fin 2) (q : Fin k → Fin 2) (x : Config 2 m) (y : Config 2 k),
    Domain x → Domain y →
      Function.Injective (Fin.append (U ∘ x) (V ∘ y)) ∧
      (∏ i, α (x i)) * (∏ i, β (y i)) *
        K (m+k) (Fin.append l q) (Fin.append (U ∘ x) (V ∘ y)) =
          ⟪point K Δ F φ l x, T (point K Δ G ψ q y)⟫_ℝ

theorem PairRule.moving (hr : PairRule K Δ T F G φ ψ U V α β)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hf : Model K F φ) (hg : Model K G ψ)
    (hu : Tracks n f w U α) (hv : Tracks n g v V β)
    (hs : HasSpinKernelLimit ν z K (m+k)) (hn : Tendsto n atTop atTop)
    (ht : Tendsto τ atTop atTop)
    (l : Fin m → Fin 2) (q : Fin k → Fin 2)
    {x : ∀ j, Fin m → ↥(shell (n (τ j)))} {y : ∀ j, Fin k → ↥(shell (n (τ j)))}
    {X : Config 2 m} {Y : Config 2 k} (hp : Domain X) (hq : Domain Y)
    (hx : Tendsto (fun j => locate (n (τ j)) (x j)) atTop (𝓝 X))
    (hy : Tendsto (fun j => locate (n (τ j)) (y j)) atTop (𝓝 Y)) :
    Tendsto (fun j => |defect ν T (column z (f (τ j)) (w (τ j)) l (x j))
      (point K Δ F φ l (locate (n (τ j)) (x j)))
      (column z (g (τ j)) (v (τ j)) q (y j))
      (point K Δ G ψ q (locate (n (τ j)) (y j)))|) atTop (𝓝 0) := by
  have hu' (i : Fin m) := hu τ ht (fun j => x j i) _ (hp.2 i) (tendsto_pi_nhds.mp hx i)
  have hv' (i : Fin k) := hv τ ht (fun j => y j i) _ (hq.2 i) (tendsto_pi_nhds.mp hy i)
  let Z (j : ℕ) := Fin.append (fun i => f (τ j) (x j i).val) (fun i => g (τ j) (y j i).val)
  have hz : Tendsto (fun j => position (mesh (n (τ j))) ∘ Z j) atTop
      (𝓝 (Fin.append (U ∘ X) (V ∘ Y))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i =>
      simp only [Z, Function.comp_apply, Fin.append_left]
      exact (hu' i).1
    | right i =>
      simp only [Z, Function.comp_apply, Fin.append_right]
      exact (hv' i).1
  obtain ⟨hi,he⟩ := hr m k l q X Y hp hq
  have hlim := hs (Fin.append l q) _ hi _ (mesh_vanishing.comp (hn.comp ht)) Z hz
  have hpair := ((tendsto_finsetProd Finset.univ (fun i _ => (hu' i).2)).mul
    (tendsto_finsetProd Finset.univ (fun i _ => (hv' i).2))).mul hlim
  erw [he] at hpair
  have hn' := (hn.comp ht).eventually (eventually_gt_atTop 0)
  have h₁ := point_limit hc hf l hp hx
    (hn'.mono fun j hj i => Transport.shell_region hj (x j i).property)
  have h₂ := point_limit hc hg q hq hy
    (hn'.mono fun j hj i => Transport.shell_region hj (y j i).property)
  have hd := (hpair.sub (h₁.inner (𝕜 := ℝ) ((T.continuous.tendsto _).comp h₂))).abs
  rw [sub_self, abs_zero] at hd
  simpa only [defect, column_pair, Z, Function.comp_apply] using! hd

theorem domain_of_limit {x : ∀ j, Fin m → ↥(shell (n j))} {p : Config 2 m}
    (hn : ∀ j, 0 < n j) (hδ : 0 < δ) (hx : ∀ j, Spaced δ (x j))
    (hp : ∀ i, p i ∈ Transport.region)
    (hl : Tendsto (fun j => locate (n j) (x j)) atTop (𝓝 p)) : Domain p := by
  refine ⟨?_, hp⟩
  intro i j hij
  by_contra hne
  have hd : δ ≤ dist (p i) (p j) :=
    ge_of_tendsto ((tendsto_pi_nhds.mp hl i).dist (tendsto_pi_nhds.mp hl j))
      (.of_forall fun a => Transport.physical_apart (hn a) (hx a) i j hne)
  rw [hij, dist_self] at hd
  exact hδ.not_ge hd

theorem PairRule.agreement (hr : PairRule K Δ T F G φ ψ U V α β)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hf : Model K F φ) (hg : Model K G ψ)
    (hu : Tracks n f w U α) (hv : Tracks n g v V β)
    (hn : Tendsto n atTop atTop) (hδ : 0 < δ) (hρ : 0 < ρ) :
    Agreement ν z n K Δ T F G φ ψ f g w v δ ρ := by
  intro m k l q ε hε
  by_contra! hfail
  have hrow (a : ℕ) : ∃ j, a ≤ j ∧ 0 < n j ∧
    ∃ x : Fin m → ↥(shell (n j)), Spaced δ x ∧
    ∃ y : Fin k → ↥(shell (n j)), Spaced ρ y ∧
      ε < |defect ν T (column z (f j) (w j) l x) (point K Δ F φ l (locate (n j) x))
        (column z (g j) (v j) q y) (point K Δ G ψ q (locate (n j) y))| := by
    obtain ⟨j,hj,hj',hn'⟩ := (hfail.and_eventually
      ((eventually_ge_atTop a).and (hn.eventually (eventually_gt_atTop 0)))).exists
    exact ⟨j,hj',hn',hj⟩
  choose τ hτ hp x hx y hy he using hrow
  let Z (j : ℕ) := (locate (n (τ j)) (x j), locate (n (τ j)) (y j))
  let D (p : ℕ) := {u : Config 2 p | ∀ i, u i ∈ Transport.region}
  have hd (p : ℕ) : IsCompact (D p) :=
    isCompact_pi_infinite (s := fun _ : Fin p => Transport.region)
      (fun _ => Transport.region_compact)
  have hz (j : ℕ) : Z j ∈ D m ×ˢ D k :=
    ⟨(domain_locate (hp j) hδ (hx j)).2, (domain_locate (hp j) hρ (hy j)).2⟩
  obtain ⟨p,hp',s,hs,hl⟩ := ((hd m).prod (hd k)).tendsto_subseq (x := Z) hz
  have ht : Tendsto τ atTop atTop := tendsto_atTop_mono hτ tendsto_id
  have hx' := domain_of_limit (x := fun j => x (s j)) (n := n ∘ (τ ∘ s))
    (fun j => hp (s j)) hδ (fun j => hx (s j)) hp'.1 hl.fst_nhds
  have hy' := domain_of_limit (x := fun j => y (s j)) (n := n ∘ (τ ∘ s))
    (fun j => hp (s j)) hρ (fun j => hy (s j)) hp'.2 hl.snd_nhds
  have ht' := hr.moving (magneticExtension_conformal hν hS h) hf hg hu hv
    (spinKernelLimit_of_conformal hν hS h _) hn (ht.comp hs.tendsto_atTop)
    l q (x := fun j => x (s j)) (y := fun j => y (s j)) hx' hy' hl.fst_nhds hl.snd_nhds
  obtain ⟨j,hj⟩ := (ht'.eventually_lt_const hε).exists
  exact (he (s j)).not_ge hj.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
