module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Translate

/-! Spatial clustering on the algebraic tensor span. The filter and
bilinear tensor convention agree with NonzeroQFT.OSClusterProduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor spatialAtInfinity)
open scoped Topology

variable {d n m : ℕ} {Label : Type*} {W : JointDistribution d Label}

def ClusterAt (W : JointDistribution d Label) (l : Fin n → Label) (b : Fin m → Label)
    (f : Test d n) (g : Test d m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ a : Point d, a 0 = 0 →
    R ^ 2 < ∑ i : Fin d, (a i.succ) ^ 2 →
    ∀ h : Test d (n + m),
      (∀ x, h x = f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j) - a)) →
      ‖W (n + m) (Fin.append l b) h - W n l f * W m b g‖ < ε

def ProductCluster (W : JointDistribution d Label) : Prop :=
  ∀ (n m : ℕ) (l : Fin n → Label) (b : Fin m → Label) (u : Fin n → Window d) (v : Fin m → Window d),
    ClusterAt W l b (SchwartzMap.productTensor u) (SchwartzMap.productTensor v)

def Cluster (W : JointDistribution d Label) : Prop :=
  ∀ (n m : ℕ) (l : Fin n → Label) (b : Fin m → Label) (f : Test d n) (g : Test d m),
    ClusterAt W l b f g

def spatialInfinity (d : ℕ) : Filter (Point d) :=
  comap (fun v : Point d => ∑ i : Fin d, v i.succ ^ 2) atTop ⊓
    principal {v : Point d | v 0 = 0}

theorem spatialInfinity_two : spatialInfinity 2 = spatialAtInfinity := rfl

theorem eventually_spatialInfinity {P : Point d → Prop} :
    (∀ᶠ v in spatialInfinity d, P v) ↔ ∃ R > (0 : ℝ),
      ∀ v : Point d, v 0 = 0 → R ^ 2 < ∑ i : Fin d, v i.succ ^ 2 → P v := by
  rw [spatialInfinity,eventually_inf_principal,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨|b| + 1,by positivity,fun v hv hR => ?_⟩
    have hbound : b ≤ (|b| + 1) ^ 2 := by nlinarith [le_abs_self b,abs_nonneg b]
    exact hb _ (hbound.trans hR.le) v rfl hv
  · rintro ⟨R,_,hR⟩
    refine ⟨R ^ 2 + 1,fun b hb v hv hv₀ => hR v hv₀ ?_⟩
    rw [hv]
    linarith

theorem clusterAt_iff (W : JointDistribution d Label) (l : Fin n → Label) (b : Fin m → Label)
    (f : Test d n) (g : Test d m) :
    ClusterAt W l b f g ↔ Tendsto (fun a => W (n+m) (Fin.append l b) (clusterTensor f g a))
      (spatialInfinity d) (𝓝 (W n l f * W m b g)) := by
  simp only [Metric.tendsto_nhds,eventually_spatialInfinity,dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨R,hR,hg⟩ := h ε hε
    exact ⟨R,hR,fun a ha hdist => hg a ha hdist (clusterTensor f g a) (fun _ => rfl)⟩
  · intro h ε hε
    obtain ⟨R,hR,hg⟩ := h ε hε
    refine ⟨R,hR,fun a ha hdist t ht => ?_⟩
    have he : t = clusterTensor f g a := SchwartzMap.ext ht
    rw [he]
    exact hg a ha hdist

theorem ProductCluster.on_span (hc : ProductCluster W) (l : Fin n → Label) (b : Fin m → Label)
    {f : Test d n} {g : Test d m} (hf : f ∈ tensorSpan d n) (hg : g ∈ tensorSpan d m) :
    Tendsto (fun a => W (n+m) (Fin.append l b) (clusterTensor f g a))
      (spatialInfinity d) (𝓝 (W n l f * W m b g)) := by
  have hright (u : Fin n → Window d) :
      Tendsto (fun a => W (n+m) (Fin.append l b) (clusterTensor (SchwartzMap.productTensor u) g a))
        (spatialInfinity d) (𝓝 (W n l (SchwartzMap.productTensor u) * W m b g)) := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,rfl⟩ := hx
      exact (clusterAt_iff _ _ _ _ _).mp (hc n m l b u v)
    | zero => simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := spatialInfinity d))
    | add _ _ _ _ h₁ h₂ => simpa [mul_add] using h₁.add h₂
    | smul c _ _ h => simpa [smul_eq_mul,mul_left_comm] using h.const_mul c
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact hright u
  | zero => simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := spatialInfinity d))
  | add _ _ _ _ h₁ h₂ => simpa [add_mul] using h₁.add h₂
  | smul c _ _ h => simpa [smul_eq_mul,mul_assoc] using h.const_mul c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
