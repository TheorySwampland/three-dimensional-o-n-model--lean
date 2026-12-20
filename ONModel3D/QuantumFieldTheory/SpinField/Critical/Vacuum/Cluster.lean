module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Spatial

/-! Uniform closure of the labelled Wightman cluster property.
As in Critical.Cluster, approximation is performed one block at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor)
open scoped Topology

variable {d n m : ℕ} {Label : Type*} {W : JointDistribution d Label}

private theorem cluster_dense {X : Type*} {L : Filter X}
    {S : Set (Test d n)} (hS : Dense S) (F : Test d n → X → ℂ)
    (G : Test d n → ℂ) (hG : Continuous G) (b : Test d n → ℝ)
    (hb : Continuous b) (hz : b 0 = 0)
    (hbound : ∀ f g v, ‖F f v - F g v‖ ≤ b (f - g))
    (hlim : ∀ g ∈ S, Tendsto (F g) L (𝓝 (G g)))
    (f : Test d n) : Tendsto (F f) L (𝓝 (G f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  have ht : Tendsto (fun g => b (f-g)) (𝓝 f) (𝓝 0) := by
    simpa only [Function.comp_def,Pi.sub_apply,id_eq,sub_self,hz] using
      (hb.comp (continuous_const (y := f) |>.sub continuous_id)).tendsto f
  have hs : ∀ᶠ g in 𝓝 f, b (f-g) < ε/3 := ht.eventually (gt_mem_nhds hδ)
  have ha := Metric.tendsto_nhds.mp (hG.tendsto f) (ε/3) hδ
  obtain ⟨g,hg,hg₁,hg₂⟩ := hS.inter_nhds_nonempty (hs.and ha)
  filter_upwards [Metric.tendsto_nhds.mp (hlim g hg) (ε/3) hδ] with v hv
  have hfg := lt_of_le_of_lt (hbound f g v) hg₁
  rw [← dist_eq_norm] at hfg
  exact (dist_triangle4 _ (F g v) (G g) _).trans_lt
    ((add_lt_add (add_lt_add hfg hv) hg₂).trans_eq (by ring))

theorem clusterAt_of_dense {S : Set (Test d n)} {T : Set (Test d m)}
    (hS : Dense S) (hT : Dense T) (hp : JointPositiveDefinite W) (ht : Translation W)
    (l : Fin n → Label) (b : Fin m → Label)
    (hc : ∀ f g, f ∈ S → g ∈ T → ClusterAt W l b f g) (f : Test d n) (g : Test d m) :
    ClusterAt W l b f g := by
  apply (clusterAt_iff _ _ _ _ _).mpr
  apply cluster_dense hS
    (fun x a => W (n+m) (Fin.append l b) (clusterTensor x g a))
    (fun x => W n l x * W m b g) ((W n l).continuous.mul_const _)
    (fun x => blockSize W (l ∘ Fin.rev) x.borchersConj * blockSize W b g)
  · exact ((continuous_blockSize W _).comp continuous_borchers).mul_const _
  · simp
  · intro x y a
    have he : clusterTensor x g a - clusterTensor y g a = clusterTensor (x-y) g a := by
      ext z
      simp [sub_mul]
    rw [← map_sub,he]
    exact clusterTensor_bound hp ht l b _ _ _
  intro x hx
  apply cluster_dense hT
    (fun y a => W (n+m) (Fin.append l b) (clusterTensor x y a))
    (fun y => W n l x * W m b y) ((W m b).continuous.const_mul _)
    (fun y => blockSize W (l ∘ Fin.rev) x.borchersConj * blockSize W b y)
  · exact (continuous_blockSize W b).const_mul _
  · simp
  · intro y z a
    have he : clusterTensor x y a - clusterTensor x z a = clusterTensor x (y-z) a := by
      ext t
      simp [mul_sub]
    rw [← map_sub,he]
    exact clusterTensor_bound hp ht l b _ _ _
  exact fun y hy => (clusterAt_iff _ _ _ _ _).mp (hc x y hx hy)

/-- The two blocks can be approximated using different dense test families. -/
theorem cluster_of_dense (s t : (n : ℕ) → Set (Test d n))
    (hs : ∀ n, Dense (s n)) (ht : ∀ n, Dense (t n)) (hp : JointPositiveDefinite W)
    (htrans : Translation W)
    (hc : ∀ (n m : ℕ) (l : Fin n → Label) (b : Fin m → Label) (f : Test d n) (g : Test d m),
      f ∈ s n → g ∈ t m → ClusterAt W l b f g) : Cluster W :=
  fun n m l b => clusterAt_of_dense (hs n) (ht m) hp htrans l b (hc n m l b)

theorem ProductCluster.tendsto (hc : ProductCluster W) (hp : JointPositiveDefinite W)
    (ht : Translation W) (l : Fin n → Label) (b : Fin m → Label) (f : Test d n) (g : Test d m) :
    Tendsto (fun a => W (n+m) (Fin.append l b) (clusterTensor f g a))
      (spatialInfinity d) (𝓝 (W n l f * W m b g)) :=
  (clusterAt_iff _ _ _ _ _).mp
    (clusterAt_of_dense (dense_tensorSpan d n) (dense_tensorSpan d m) hp ht l b
      (fun _ _ hx hy => (clusterAt_iff _ _ _ _ _).mpr (hc.on_span l b hx hy)) f g)

/-- Product clustering, positivity and translation invariance give the
cluster field of the full multiplet. No growth condition is needed. -/
theorem ProductCluster.joint (hc : ProductCluster W) (hp : JointPositiveDefinite W)
    (ht : Translation W) : Cluster W :=
  fun _ _ l b f g => (clusterAt_iff _ _ _ _ _).mpr (hc.tendsto hp ht l b f g)

theorem productCluster_iff (hp : JointPositiveDefinite W) (ht : Translation W) :
    ProductCluster W ↔ Cluster W :=
  ⟨fun hc => hc.joint hp ht,fun hc n m l b _ _ => hc n m l b _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
